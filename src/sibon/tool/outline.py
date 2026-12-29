"""What a person has to read of a module: everything but the bodies that are proved.

The outline is Python too. It keeps signatures, contracts, classes with their invariants, constants and types. It also keeps the
bodies that nothing checks (`@trusted` functions), those with an `assume`, and those that give the contracts their meaning
(`@ghost` functions, invariants, special methods such as `__lt__`, and every function that a contract, a default or a constant
calls, directly or through others). A comment says which trusted functions a proof relies on. In doubt, a body is kept.
"""
from __future__ import annotations

import ast
import difflib
import re
import subprocess
from collections.abc import Iterable, Iterator, Mapping
from pathlib import Path

from sibon.tool.replay.instrument import decorated
from sibon.tool.source import SourceFile
from sibon.tool.surface.blocks import FunctionNode, body_after_docstring, has_docstring, is_spec_block

_WHOLE = "trusted", "ghost", "invariant", "abstractmethod"


def _contract(node: FunctionNode) -> ast.stmt | None:
    """The block at the start of a function. It can begin with names for expressions, and end with steps of the proof."""
    body = body_after_docstring(node.body)
    return body[0] if body and is_spec_block(body[0]) else None


def _special(node: FunctionNode) -> bool:
    return node.name.startswith("__") and node.name.endswith("__")


def _whole(node: FunctionNode) -> bool:
    return _special(node) or any(decorated(node, d) for d in _WHOLE)


def _functions(tree: ast.Module) -> Iterator[FunctionNode]:
    for node in tree.body:
        yield from (n for n in ([node] if not isinstance(node, ast.ClassDef) else node.body) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)))


def _names(node: ast.AST, owner: FunctionNode | None) -> set[str]:
    """The names that a part of `owner` uses. Methods and properties are found by their names alone, so that there can be too many
    functions, but never too few.
    """
    params = {a.arg for a in ast.walk(owner.args) if isinstance(a, ast.arg)} if owner is not None else set[str]()
    return {n.attr if isinstance(n, ast.Attribute) else n.id for n in ast.walk(node)
            if isinstance(n, ast.Attribute) or isinstance(n, ast.Name) and n.id not in params}


def _assumes(node: FunctionNode) -> bool:
    return any(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "assume" for n in ast.walk(node))


def _is_capability(node: ast.ClassDef) -> bool:
    """The host implements its methods, and nothing checks them."""
    return any(isinstance(b, ast.Name) and b.id == "Protocol" for b in node.bases)


def _calls_of_parameters(node: FunctionNode) -> Iterator[tuple[str, str]]:
    """The type of a parameter and the method that is used. A capability is always the whole type of a parameter, or `Mut[...]` of it."""
    types = {a.arg: {n.id for n in ast.walk(a.annotation) if isinstance(n, ast.Name)}
             for a in ast.walk(node.args) if isinstance(a, ast.arg) and a.annotation is not None}
    for n in ast.walk(node):
        if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name):
            yield from ((name, n.attr) for name in types.get(n.value.id, ()))


class Outlines:
    """The modules of a program. The bodies of the functions in `words` belong to the meaning of the contracts."""

    def __init__(self, sources: Iterable[SourceFile]) -> None:
        self.modules = [(src, ast.parse(src.text)) for src in sources]
        self.functions = [f for _, tree in self.modules for f in _functions(tree)]
        self.uses: dict[str, set[str]] = {}                        # the names in everything that has a name
        everywhere: set[str] = set()                               # what no name leads to: operators, `len`, `str`, creating objects
        outside: set[str] = set()
        for _, tree in self.modules:
            for node in tree.body:
                if isinstance(node, ast.ImportFrom):
                    for alias in node.names:
                        self._add(alias.asname or alias.name, {alias.name})
                for part in node.body if isinstance(node, ast.ClassDef) else [node]:
                    if not isinstance(part, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        outside |= _names(part, None)
        hosts = {c.name: c for _, tree in self.modules for c in tree.body if isinstance(c, ast.ClassDef) and _is_capability(c)}
        for node in self.functions:
            names = _names(node, node)
            names |= {f"{c}.{method}" for name, method in _calls_of_parameters(node) for c in self._reached({name}) & hosts.keys()}
            self._add(node.name, names)
            if _special(node) or decorated(node, "invariant"):
                everywhere |= names | {node.name}
        contracts = {n for f in self.functions if (b := _contract(f)) is not None for n in _names(b, f)}
        self.words = self._reached({f.name for f in self.functions if _whole(f)} | contracts | outside)
        self.unproved = {f.name for f in self.functions if decorated(f, "trusted") or _assumes(f)}
        self.unproved |= {f"{c}.{f.name}" for c, node in hosts.items() for f in node.body if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef))}
        self.always = self._reached(everywhere | outside) & self.unproved

    def _add(self, name: str, names: set[str]) -> None:
        self.uses.setdefault(name, set()).update(names)

    def _reached(self, names: set[str]) -> set[str]:
        found, waiting = {*names}, [*names]
        while waiting:
            new = self.uses.get(waiting.pop(), set()) - found
            found |= new
            waiting += new
        return found

    def of(self, src: SourceFile, changes: Mapping[int, str] | None = None) -> str:
        """`changes`: what is known without a clause about a function, by its line."""
        tree = next(tree for other, tree in self.modules if other is src)
        lines = re.split("\r\n|\r|\n", src.text)                   # `splitlines` also splits at form feeds, which the parser does not
        hosted = [f.lineno for c in tree.body if isinstance(c, ast.ClassDef) and _is_capability(c) for f in c.body]
        for node in sorted(_functions(tree), key=lambda f: f.lineno, reverse=True):
            if node.name in self.words or _whole(node) or _assumes(node) or node.lineno in hosted:
                continue
            block = _contract(node)
            kept = [*node.body[:int(has_docstring(node.body))], *([block] if block is not None else [])]
            rest = [s for s in node.body if s not in kept]
            if not rest:
                continue
            start, end = rest[0].lineno - 1, node.end_lineno or node.lineno
            header = kept[-1].end_lineno or start if kept else start
            if lines[start][:rest[0].col_offset].strip() or header > start:    # it shares a line with something that stays
                continue
            if node.name.startswith("_") and node in tree.body:    # no other module can import it
                first = min([node.lineno, *(d.lineno for d in node.decorator_list)]) - 1
                while first > 0 and not lines[first - 1].strip():
                    first -= 1
                del lines[first:end]
                continue
            while not kept and lines[header - 1].lstrip().startswith("#"):
                header -= 1
            relies = sorted((self._reached({node.name}) & self.unproved) | self.always)
            notes = [n for n in ((changes or {}).get(node.lineno), f"relies on {', '.join(relies)}" if relies else None) if n is not None]
            lines[header:end] = [" " * rest[0].col_offset + "..." + (f"  # {'; '.join(notes)}" if notes else "")]
        return "\n".join(lines).rstrip() + "\n"


class NoRevision(Exception):
    """Git does not have the revision, or there is no repository."""


def at_revision(path: Path, revision: str) -> str | None:
    """The text of a file in a git revision. None: it had no such file."""
    folder = path.resolve().parent

    def git(*args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(["git", "-C", str(folder), *args], capture_output=True, text=True, encoding="utf-8")

    known = git("rev-parse", "--verify", "--quiet", "--end-of-options", f"{revision}^{{commit}}")
    if known.returncode != 0:
        raise NoRevision(f"git has no revision `{revision}` for {path}")
    shown = git("show", f"{known.stdout.strip()}:./{path.name}")
    return shown.stdout if shown.returncode == 0 else None


def removed(folder: Path, revision: str) -> list[Path]:
    """The Python files below a directory that the revision has and the working tree does not."""
    said = subprocess.run(["git", "-C", str(folder), "diff", "--name-only", "--diff-filter=D", "--relative", "-z", "--end-of-options", revision, "--", "."],
                          capture_output=True, text=True, encoding="utf-8")
    return [folder / name for name in said.stdout.split("\0") if name.endswith(".py")]


def difference(old: str, new: str, path: Path, revision: str) -> str:
    return "".join(difflib.unified_diff(old.splitlines(keepends=True), new.splitlines(keepends=True), f"{path} ({revision})", str(path)))
