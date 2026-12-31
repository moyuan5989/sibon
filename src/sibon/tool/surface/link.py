"""Modules that import each other, as one program.

The definitions of the imported modules go in front of those of the module that is checked, so that every later stage
sees a single module. A definition gets another name if a different module uses its name for something else.
"""
from __future__ import annotations

import ast
import re
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from functools import cached_property
from pathlib import Path

from sibon.tool.diag import Diagnostic
from sibon.tool.source import Found, SourceFile, Span
from sibon.tool.surface.blocks import bound_names, parse
from sibon.tool.surface.names import COMMON_WORDS, IMPORT_WHITELIST

_WORD = re.compile(r"[^\W\d]\w*")
FOUND = "_found_"                                # the names of invariants that are not in the source start like this
ROOT_MARKERS = ("pyproject.toml", ".git")


@dataclass
class Program(SourceFile):
    """The module that is checked, followed by the text of the modules that it needs, each one after its own imports.

    `origins` has the module that each import statement refers to, by the position of the importing module, the name of
    the module in the statement, and its leading dots.
    """
    parts: tuple[SourceFile, ...] = ()
    origins: dict[tuple[int, str, int], int] = field(default_factory=dict[tuple[int, str, int], int])
    names: dict[str, str] = field(default_factory=dict[str, str], compare=False)     # what a user calls a definition with another name

    invariants: tuple[SourceFile, ...] = ()     # the text of `found`, one module for each part that has such classes
    owners: tuple[int, ...] = ()                # the parts that they belong to

    @cached_property
    def _files(self) -> tuple[SourceFile, ...]:
        return *self.parts, *self.invariants

    @cached_property
    def _first_lines(self) -> list[int]:
        """The number of lines in front of each file."""
        found = [0]
        for file in self._files:
            found.append(found[-1] + len(file.lines))
        return found

    def _file(self, line: int) -> int:
        return next((i for i, first in enumerate(self._first_lines[1:]) if line <= first), len(self._files) - 1)

    def _part(self, line: int) -> int:
        index = self._file(line)
        return index if index < len(self.parts) else self.owners[index - len(self.parts)]

    def region(self, line: int, col: int, end_line: int, end_col: int) -> Span:
        index = self._file(line)
        first = self._first_lines[index]
        return self._files[index].region(line - first, col, end_line - first, end_col)

    def order(self, node: ast.AST) -> tuple[int, int]:
        line: int = getattr(node, "lineno")
        return (self._part(line) or len(self.parts)), line

    def lines_of(self, file: str) -> list[str]:
        return next(part.lines for part in self._files if part.path == file)

    def owns(self, node: ast.AST) -> bool:
        return self._part(getattr(node, "lineno")) == 0

    def assemble(self, tree: ast.Module) -> ast.Module:
        bodies: list[list[ast.stmt]] = [[] for _ in self.parts]
        for stmt in tree.body:
            # Future imports apply to one file. Replay already compiles with postponed annotations.
            if isinstance(stmt, ast.ImportFrom) and stmt.module == "__future__" and not stmt.level:
                continue
            if self._file(stmt.lineno) < len(self.parts):
                bodies[self._part(stmt.lineno)].append(stmt)
            elif isinstance(stmt, ast.ClassDef):
                _extend(bodies[self._part(stmt.lineno)], stmt)
        tree.body, renamed = _join(bodies, self.origins, set(_WORD.findall(self.text)))
        self.names = {new: name if number is None else f"{Path(self.parts[number].path).stem}.{name}" for new, (number, name) in renamed.items()}
        return tree

    def shown(self, text: str) -> str:
        return _WORD.sub(lambda found: self.names.get(found[0], found[0]), text) if self.names else text


def parts(src: SourceFile) -> tuple[SourceFile, ...]:
    return src.parts if isinstance(src, Program) else (src,)


def program(parts: Sequence[SourceFile], origins: dict[tuple[int, str, int], int]) -> SourceFile:
    """`parts` starts with the module to check. Every other module comes after the ones that it imports."""
    found = parts[0].found
    if len(parts) == 1 and not found:
        return parts[0]
    ended = [SourceFile(p.path, p.text if p.text.endswith(("\n", "\r")) else p.text + "\n") for p in parts]
    numbers = {Path(p.path).resolve(): i for i, p in reversed([*enumerate(parts)])}
    texts: dict[int, list[str]] = {}
    for i, each in enumerate(found):
        if (number := numbers.get(Path(each.file).resolve())) is not None:
            texts.setdefault(number, []).append(f"class {each.cls}:\n    @invariant\n    def {FOUND}{i}(self) -> bool:\n        return {each.claim}\n")
    invariants = tuple(SourceFile(f"<invariants of {parts[n].path}>", "".join(some)) for n, some in texts.items())
    return Program(parts[0].path, "".join(p.text for p in (*ended, *invariants)), found, tuple(ended), origins, invariants=invariants, owners=tuple(texts))


def _extend(body: list[ast.stmt], addition: ast.ClassDef) -> None:
    """Add methods to a class of a module, and the import of `invariant` if the module lacks it."""
    cls = next((s for s in body if isinstance(s, ast.ClassDef) and s.name == addition.name), None)
    if cls is None:
        return
    imported = (a.asname or a.name for s in body if isinstance(s, ast.ImportFrom) and s.module == "sibon" for a in s.names if a.name == "invariant")
    name = next(imported, None)
    if name is None:
        if "invariant" in _identifiers(body):
            return
        body.insert(0, ast.fix_missing_locations(ast.copy_location(ast.ImportFrom("sibon", [ast.alias("invariant")], 0), body[0])))
        name = "invariant"
    for method in addition.body:
        assert isinstance(method, ast.FunctionDef) and isinstance(method.decorator_list[0], ast.Name)
        method.decorator_list[0].id = name
        cls.body.append(method)
        for word in (n for n in ast.walk(method) if isinstance(n, ast.Name) and n.id in COMMON_WORDS):
            here = f"%{word.id}"                                # the program can use the name for something else
            if all(a.asname != here for s in body if isinstance(s, ast.ImportFrom) for a in s.names):
                body.insert(0, ast.fix_missing_locations(ast.copy_location(ast.ImportFrom("sibon", [ast.alias(word.id, here)], 0), body[0])))
            word.id = here


type Packed = tuple[Sequence[tuple[str, str]], Sequence[tuple[int, str, int, int]], Sequence[tuple[str, str, str]]]


def packed(src: SourceFile) -> Packed:
    """A program as plain data, for another process."""
    if not isinstance(src, Program):
        return [(src.path, src.text)], [], []
    return ([(p.path, p.text) for p in src.parts], [(*key, target) for key, target in src.origins.items()],
            [(f.file, f.cls, f.claim) for f in src.found])


def unpacked(data: Packed) -> SourceFile:
    parts, origins, found = data
    files = [SourceFile(path, text) for path, text in parts]
    files[0].found = tuple(Found(*each) for each in found)
    return program(files, {(n, m, dots): target for n, m, dots, target in origins})


# --- finding modules --------------------------------------------------------------------------------------------

def is_module_import(stmt: ast.stmt) -> bool:
    """Whether a statement imports from another Sibon module, and not from the vocabulary."""
    if not isinstance(stmt, ast.ImportFrom):
        return False
    module = stmt.module or ""
    return stmt.level > 0 or not (module == "__future__" or module in IMPORT_WHITELIST or module.startswith("sibon."))


def _candidates(importer: Path, stmt: ast.ImportFrom) -> list[Path]:
    """The files that an import can mean. An absolute one is looked up from every directory of the project."""
    folder = importer.resolve().parent
    parts = (stmt.module or "").split(".")
    if stmt.level:
        above = [folder, *folder.parents]
        roots = [above[min(stmt.level, len(above)) - 1]]
    else:
        roots = list[Path]()
        for directory in (folder, *folder.parents):
            roots.append(directory)
            if any((directory / marker).exists() for marker in ROOT_MARKERS):
                break
    found = [root.joinpath(*parts) for root in roots]
    return [file for base in found for file in (base.with_name(base.name + ".py"), base / "__init__.py") if file.is_file()]


class _Loader:
    def __init__(self, src: SourceFile) -> None:
        self.parts = [src]
        self.origins: dict[tuple[int, str, int], int] = {}
        self.diagnostics: list[Diagnostic] = []
        self._order: list[int] = []
        self._numbers = {Path(src.path).resolve(): 0}
        self._waiting: list[int] = []
        self._load(0)

    def _report(self, code: str, importer: int, stmt: ast.stmt, message: str) -> None:
        self.diagnostics.append(Diagnostic(code, self.parts[importer].span(stmt), message))

    def _load(self, number: int) -> None:
        self._waiting.append(number)
        src = self.parts[number]
        try:
            body = parse(src).body
        except (SyntaxError, ValueError):                 # the syntax stage reports it
            body = []
        for stmt in body:
            if isinstance(stmt, ast.ImportFrom) and is_module_import(stmt):
                target = self._find(number, stmt)
                if target is not None:
                    self.origins[number, stmt.module or "", stmt.level] = target
        self._waiting.pop()
        self._order.append(number)

    def _find(self, importer: int, stmt: ast.ImportFrom) -> int | None:
        shown = "." * stmt.level + (stmt.module or "")
        if stmt.module is None:
            self._report("S103", importer, stmt, f"import the names themselves: `from {shown}module import name`")
            return None
        files = _candidates(Path(self.parts[importer].path), stmt)
        if not files:
            self._report("S102", importer, stmt, f"there is no Sibon module `{shown}` in this project")
            return None
        if len(files) > 1:
            self._report("S102", importer, stmt, f"`{shown}` can be {' or '.join(map(str, files))}")
            return None
        file = files[0]
        number = self._numbers.get(file)
        if number is None:
            try:
                src = SourceFile(_shown_path(file), file.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError) as error:
                self._report("S102", importer, stmt, f"`{shown}` cannot be read: {error}")
                return None
            if src.edition is None:
                self._report("S102", importer, stmt, f"`{shown}` is ordinary Python, without `# sibon: 2027` in its first line")
                return None
            number = self._numbers[file] = len(self.parts)
            self.parts.append(src)
            self._load(number)
        elif number in self._waiting:
            self._report("S102", importer, stmt, f"`{shown}` imports this module, directly or through others")
            return None
        self._check_names(importer, stmt, number, shown)
        return number

    def _check_names(self, importer: int, stmt: ast.ImportFrom, number: int, shown: str) -> None:
        try:
            tree = parse(self.parts[number])
        except (SyntaxError, ValueError):
            return
        defined = {n for s in tree.body for n in _defined(s)}
        for alias in stmt.names:
            if alias.name.startswith("_"):
                self._report("S104", importer, stmt, f"`{alias.name}` is private to `{shown}`")
            elif alias.name not in defined:
                self._report("S104", importer, stmt, f"`{shown}` does not define `{alias.name}`")

    def ordered(self) -> SourceFile:
        order = [0, *(n for n in self._order if n != 0)]
        places = {n: i for i, n in enumerate(order)}
        return program([self.parts[n] for n in order], {(places[n], m, k): places[t] for (n, m, k), t in self.origins.items()})


def _shown_path(file: Path) -> str:
    here = Path.cwd()
    return str(file.relative_to(here) if file.is_relative_to(here) else file)


def load_imports(src: SourceFile) -> tuple[SourceFile, list[Diagnostic]]:
    """The program that consists of a module and everything that it imports."""
    loader = _Loader(src)
    return loader.ordered(), loader.diagnostics


# --- one module out of many ----------------------------------------------------------------------------------------

def _defined(stmt: ast.stmt) -> list[str]:
    """The names that a top-level statement defines, without imports."""
    match stmt:
        case ast.FunctionDef(name=name) | ast.AsyncFunctionDef(name=name) | ast.ClassDef(name=name):
            return [name]
        case ast.TypeAlias(name=ast.Name(id=name)) | ast.AnnAssign(target=ast.Name(id=name)):
            return [name]
        case ast.Assign(targets=targets):
            return [t.id for t in targets if isinstance(t, ast.Name)]
        case _:
            return []


def _identifiers(body: Iterable[ast.stmt]) -> set[str]:
    found: set[str] = set()
    for node in (n for stmt in body for n in ast.walk(stmt)):
        match node:
            case ast.Name(id=name) | ast.arg(arg=name) | ast.TypeVar(name=name) | ast.FunctionDef(name=name) \
                    | ast.AsyncFunctionDef(name=name) | ast.ClassDef(name=name):
                found.add(name)
            case ast.ExceptHandler(name=str(name)) | ast.MatchAs(name=str(name)):
                found.add(name)
            case ast.alias(name=name, asname=asname):
                found.add(asname or name)
            case _:
                pass
    return found


type _Definition = tuple[int | str, str]            # the number of a module of the program, or the name of a library, and a name


def _join(bodies: Sequence[list[ast.stmt]], origins: dict[tuple[int, str, int], int],
          taken: set[str]) -> tuple[list[ast.stmt], dict[str, tuple[int | None, str]]]:
    """The statements of all modules. Also the new names, each with its module and old name; an import from a library has no module.

    `taken`: the words in the program. A new name is none of them, so that a message can show the old one instead.
    """
    used = [_identifiers(body) for body in bodies]
    bound: list[dict[str, _Definition]] = []            # what the top-level names of each module refer to
    for number, body in enumerate(bodies):
        names: dict[str, _Definition] = {n: (number, n) for stmt in body for n in _defined(stmt)}
        for stmt in body:
            if isinstance(stmt, ast.ImportFrom) and is_module_import(stmt):
                origin = origins[number, stmt.module or "", stmt.level]
                names |= {alias.asname or alias.name: (origin, alias.name) for alias in stmt.names}
            elif isinstance(stmt, ast.ImportFrom):
                names |= {alias.asname or alias.name: (stmt.module or "", alias.name) for alias in stmt.names}
        bound.append(names)
    final: dict[_Definition, str] = {}
    imported: list[dict[str, str]] = [{} for _ in bodies]       # new names for what a module imports from a library
    renamed: dict[str, tuple[int | None, str]] = {}

    def fresh(name: str, number: int, module: int | None) -> str:
        chosen, suffix = f"{name}_{number}", number
        while chosen in taken:
            suffix += 1
            chosen = f"{name}_{suffix}"
        taken.add(chosen)
        renamed[chosen] = (module, name)
        return chosen

    for number, body in enumerate(bodies):
        own = [n for stmt in body for n in _defined(stmt)]
        for name in (*own, *(n for n, d in bound[number].items() if isinstance(d[0], str))):
            definition = (number, name) if name in own else bound[number][name]
            chosen = name
            if number != 0 and any(name in used[m] and bound[m].get(name) != definition for m in range(len(bodies)) if m != number):
                chosen = fresh(name, number, number if name in own else None)
            if name in own:
                final[definition] = chosen
            else:
                imported[number][name] = chosen
    joined: list[ast.stmt] = []
    vocabulary: set[tuple[str, str, str | None]] = set()
    for number in (*range(1, len(bodies)), 0):
        # What a module uses and does not define has no meaning, even if the first module defines it.
        missing = sorted(used[number] & bound[0].keys() - bound[number].keys())
        renamer = _Renamer({n: imported[number].get(n) or final.get(d, d[1]) for n, d in bound[number].items()}
                           | {n: fresh(n, number, None) for n in missing})
        added: set[tuple[str, str, str | None]] = set()
        for stmt in bodies[number]:
            if isinstance(stmt, ast.ImportFrom):
                if is_module_import(stmt):
                    continue
                module = stmt.module or ""
                for alias in stmt.names:
                    local = alias.asname or alias.name
                    if (chosen := imported[number].get(local, local)) != local:
                        alias.asname = chosen
                stmt.names = [a for a in stmt.names if (module, a.name, a.asname) not in vocabulary]
                added |= {(module, a.name, a.asname) for a in stmt.names}
                if not stmt.names:
                    continue
            renamer.top_level(stmt)
            joined.append(stmt)
        vocabulary |= added
    return joined, renamed


class _Renamer(ast.NodeVisitor):
    """Renames the uses of top-level names, but not local names that hide them."""

    def __init__(self, names: dict[str, str]) -> None:
        self.names = {old: new for old, new in names.items() if old != new}
        self.hidden: frozenset[str] = frozenset()

    def top_level(self, stmt: ast.stmt) -> None:
        if not self.names:
            return
        self.visit(stmt)
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            stmt.name = self.names.get(stmt.name, stmt.name)

    def _within(self, names: Iterable[str], nodes: Iterable[ast.AST]) -> None:
        saved = self.hidden
        self.hidden |= frozenset(names)
        for node in nodes:
            self.visit(node)
        self.hidden = saved

    def visit_Name(self, node: ast.Name) -> None:
        if node.id not in self.hidden:
            node.id = self.names.get(node.id, node.id)

    def visit_ClassDef(self, node: ast.ClassDef) -> None:
        for part in (*node.decorator_list, *node.bases, *node.keywords):
            self.visit(part)
        saved = self.hidden
        self.hidden |= {p.name for p in node.type_params if isinstance(p, ast.TypeVar)}
        for param in node.type_params:
            self.visit(param)
        for stmt in node.body:
            if isinstance(stmt, ast.AnnAssign):         # the target is a field
                self.visit(stmt.annotation)
                if stmt.value is not None:
                    self.visit(stmt.value)
            elif not isinstance(stmt, ast.Assign):
                self.visit(stmt)
            else:
                self.visit(stmt.value)
        self.hidden = saved

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self._function(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        self._function(node)

    def _function(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> None:
        for decorator in node.decorator_list:
            self.visit(decorator)
        types = [p.name for p in node.type_params if isinstance(p, ast.TypeVar)]
        self._within(types, [node.args, *node.type_params, *([node.returns] if node.returns is not None else [])])
        self._within([*types, *_parameters(node.args), *bound_names(node.body)], node.body)

    def visit_Lambda(self, node: ast.Lambda) -> None:
        self.visit(node.args)
        self._within(_parameters(node.args), [node.body])

    def _comprehension(self, node: ast.ListComp | ast.SetComp | ast.DictComp | ast.GeneratorExp) -> None:
        self.visit(node.generators[0].iter)
        targets = {n.id for g in node.generators for n in ast.walk(g.target) if isinstance(n, ast.Name)}
        parts = [node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt]
        parts += [g.iter for g in node.generators[1:]] + [c for g in node.generators for c in g.ifs]
        # Python 3.15 has `{**d for d in ds}`, where the value is missing.
        self._within(targets, [p for p in parts if p is not None])      # pyright: ignore[reportUnnecessaryComparison]

    visit_ListComp = visit_SetComp = visit_DictComp = visit_GeneratorExp = _comprehension


def _parameters(args: ast.arguments) -> list[str]:
    return [a.arg for a in args.posonlyargs + args.args + args.kwonlyargs]
