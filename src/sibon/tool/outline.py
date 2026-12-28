"""What a person has to read of a module: everything but the bodies that are proved.

The outline is Python too. It keeps signatures, contracts, classes with their invariants, constants and types. It also keeps the
bodies that nothing checks (`@trusted` functions), those with an `assume`, and those that give the contracts their meaning
(`@ghost` functions, invariants, special methods such as `__lt__`, and every function that a contract, a default or a constant
calls, directly or through others).
"""
from __future__ import annotations

import ast
import difflib
import subprocess
from collections.abc import Collection, Iterator, Sequence
from pathlib import Path

from sibon.tool.replay.instrument import decorated
from sibon.tool.source import SourceFile
from sibon.tool.surface.blocks import FunctionNode, body_after_docstring, has_docstring, is_spec_block

_WHOLE = "trusted", "ghost", "invariant", "abstractmethod"


def _contract(node: FunctionNode) -> ast.stmt | None:
    """The block at the start of a function. It can begin with names for expressions, and end with steps of the proof."""
    body = body_after_docstring(node.body)
    return body[0] if body and is_spec_block(body[0]) else None


def _whole(node: FunctionNode) -> bool:
    return node.name.startswith("__") and node.name.endswith("__") or any(decorated(node, d) for d in _WHOLE)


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


def vocabulary(trees: Sequence[ast.Module]) -> set[str]:
    """The names that the meaning of the contracts depends on."""
    functions = [f for tree in trees for f in _functions(tree)]
    found = {f.name for f in functions if _whole(f)}
    waiting: list[tuple[ast.AST, FunctionNode | None]] = [(b, f) for f in functions if (b := _contract(f)) is not None]
    waiting += [(f, f) for f in functions if f.name in found]
    waiting += [(s, None) for tree in trees for n in tree.body for s in (n.body if isinstance(n, ast.ClassDef) else [n])
                if not isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef))]
    while waiting:
        new = {name for node, owner in waiting for name in _names(node, owner)} - found
        found |= new
        waiting = [(f, f) for f in functions if f.name in new]
    return found


def outline(src: SourceFile, words: Collection[str]) -> str:
    """`words`: the functions whose bodies belong to the meaning of the contracts."""
    tree = ast.parse(src.text)
    lines = src.text.splitlines()
    for node in sorted(_functions(tree), key=lambda f: f.lineno, reverse=True):
        end = node.end_lineno or node.lineno
        if node.name in words or _whole(node) or _assumes(node):
            continue
        block = _contract(node)
        kept = [s for s in node.body[:int(has_docstring(node.body))] + ([block] if block is not None else [])]
        rest = [s for s in node.body if s not in kept]
        header = max((k.end_lineno or 0 for k in kept), default=0) or rest[0].lineno - 1 if rest else end
        if not rest or rest[0].lineno <= max(header, node.lineno):                 # nothing to leave out, or all on one line
            continue
        if node.name.startswith("_"):                              # only the module itself uses it
            first = min([node.lineno, *(d.lineno for d in node.decorator_list)])
            del lines[first - 1:end]
            continue
        while not kept and header > node.lineno and lines[header - 1].lstrip().startswith("#"):
            header -= 1
        lines[header:end] = [" " * rest[0].col_offset + "..."]
    made: list[str] = []
    for line in lines:                                             # what is left out can leave several empty lines
        if line.strip() or len(made) < 2 or made[-1].strip() or made[-2].strip():
            made.append(line)
    return "\n".join(made).rstrip() + "\n"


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
