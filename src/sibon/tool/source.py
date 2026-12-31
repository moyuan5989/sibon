"""Source files, positions and spans.

`ast` reports columns as UTF-8 byte offsets. Everything the checker shows or edits uses
character offsets, so the conversion happens here and nowhere else.
"""
from __future__ import annotations

import ast
import re
from dataclasses import dataclass
from functools import cached_property

EDITION_RE = re.compile(r"#\s*sibon:\s*(\S+)\s*$")
LINE_RE = re.compile(r"[^\r\n]*(?:\r\n|\r|\n|$)")
KNOWN_EDITIONS = frozenset({"2027"})


@dataclass(frozen=True, slots=True)
class Span:
    """A region of a file. Lines are 1-based, columns are 1-based character columns."""

    file: str
    line: int
    col: int
    end_line: int
    end_col: int


@dataclass(frozen=True, slots=True)
class Found:
    """An invariant of a class that is not in its source."""
    file: str
    cls: str
    claim: str


@dataclass
class SourceFile:
    path: str
    text: str
    found: tuple[Found, ...] = ()               # for the classes of the program that consists of this module and its imports

    @cached_property
    def lines(self) -> list[str]:
        """Lines as Python counts them: `str.splitlines` would also split at a form feed or U+2028."""
        return [line for line in LINE_RE.findall(self.text) if line]

    @cached_property
    def line_starts(self) -> list[int]:
        starts = [0]
        for line in self.lines:
            starts.append(starts[-1] + len(line))
        return starts

    @property
    def edition(self) -> str | None:
        """The edition named on the first line, or None for an ordinary Python file."""
        if not self.lines:
            return None
        match = EDITION_RE.match(self.lines[0].strip())
        return match.group(1) if match else None

    def char_col(self, line: int, byte_col: int) -> int:
        """0-based character column of a 0-based byte column on a 1-based line."""
        if line - 1 >= len(self.lines):
            return byte_col
        raw = self.lines[line - 1].encode("utf-8")
        return len(raw[:byte_col].decode("utf-8", errors="replace"))

    def offset(self, line: int, byte_col: int) -> int:
        """Character offset into `text` of an `ast` position."""
        if line - 1 >= len(self.lines):
            return len(self.text)
        return self.line_starts[line - 1] + self.char_col(line, byte_col)

    def node_range(self, node: ast.AST) -> tuple[int, int]:
        """Character offsets [start, end) of a node that has positions."""
        lineno: int = getattr(node, "lineno")
        col: int = getattr(node, "col_offset")
        end_lineno: int | None = getattr(node, "end_lineno", None)
        end_col: int | None = getattr(node, "end_col_offset", None)
        start = self.offset(lineno, col)
        end = self.offset(end_lineno, end_col) if end_lineno is not None and end_col is not None else start
        return start, end

    def segment(self, node: ast.AST) -> str:
        """The text of a node. A clause that the checker has added can bring one of its own."""
        said: str | None = getattr(node, "said", None)
        if said is not None:
            return said
        start, end = self.node_range(node)
        return self.text[start:end]

    def span(self, node: ast.AST) -> Span:
        lineno: int = getattr(node, "lineno", 1)
        col: int = getattr(node, "col_offset", 0)
        end_lineno: int = getattr(node, "end_lineno", None) or lineno
        end_col: int = getattr(node, "end_col_offset", None) or col
        return self.region(lineno, col, end_lineno, end_col)

    def region(self, line: int, col: int, end_line: int, end_col: int) -> Span:
        """The span between two positions as `ast` and code objects report them."""
        return Span(self.path, line, self.char_col(line, col) + 1, end_line, self.char_col(end_line, end_col) + 1)

    def header(self, node: ast.stmt) -> Span:
        """The first line of a statement, from where the statement starts."""
        return self.region(node.lineno, node.col_offset, node.lineno, len(self.lines[node.lineno - 1].rstrip().encode()))

    def order(self, node: ast.AST) -> tuple[int, int]:
        """Sorts nodes in the order in which the program evaluates them when it starts."""
        return 0, getattr(node, "lineno")

    def shown(self, text: str) -> str:
        """A message with names as the user wrote them."""
        return text

    def lines_of(self, file: str) -> list[str]:
        """The lines that the spans of a file refer to."""
        return self.lines

    def owns(self, node: ast.AST) -> bool:
        """Whether a node belongs to this module, and not to one that it imports."""
        return True

    def assemble(self, tree: ast.Module) -> ast.Module:
        """The program that the parsed text stands for."""
        return tree

    def indent_of(self, line: int) -> str:
        text = self.lines[line - 1]
        return text[: len(text) - len(text.lstrip())]
