"""BIR: programs with explicit places, evaluation order and argument modes.

Every intermediate result has a name. Names that start with `%` are temporaries. An operand that denotes a
mutable value is a place with a mode; it is read when the statement that contains it runs. Statements appear
in the order in which CPython evaluates the program.
"""
from __future__ import annotations

import ast
from collections.abc import Generator, Iterable, Mapping
from dataclasses import dataclass, field
from typing import Literal

from sibon.tool.source import Span
from sibon.tool.types.ty import UNKNOWN, Member, Ty

# --- places and operands ----------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Field:
    """A field of a record or of an exception."""
    name: str


@dataclass(frozen=True, slots=True)
class Item:
    """A component of a fixed tuple. The index is not negative."""
    index: int


@dataclass(frozen=True, slots=True)
class At:
    """An element of a list, tuple or dictionary. None stands for an unknown index."""
    index: Const | Use | Global | None


type Projection = Field | Item | At


def history(owner: str, method: str) -> str:
    """The name of what `calls(owner.method)` stands for. No variable has such a name."""
    return f"calls({owner}.{method})"


def is_history(name: str) -> bool:
    return name.startswith("calls(")


@dataclass(frozen=True, slots=True)
class Place:
    """`open`: it stands for any place in it, and for itself. Only the views of the borrow checker are."""
    root: str
    path: tuple[Projection, ...] = ()
    open: bool = False

    def then(self, *more: Projection) -> Place:
        return self if self.open else Place(self.root, self.path + more)


# copy: an immutable value. ro, mut: a borrow for the duration of the statement; in `Let`, ro binds a view.
# move: ownership goes to the consumer. take: a move from a whole owned name, otherwise a view.
type Mode = Literal["copy", "ro", "mut", "move", "take"]


@dataclass(frozen=True, slots=True)
class Const:
    value: int | bool | str | Member | None


@dataclass(frozen=True, slots=True)
class Global:
    """A module constant."""
    name: str


@dataclass(frozen=True, slots=True)
class Use:
    """`ty` is what the checker knows about the value here. It can be narrower than the type of the place."""
    place: Place
    mode: Mode = "copy"
    span: Span | None = field(default=None, compare=False)
    ty: Ty = field(default=UNKNOWN, compare=False)


@dataclass(frozen=True, slots=True)
class FunctionRef:
    """A top-level function or a builtin function, as a value."""
    name: str


@dataclass(frozen=True, slots=True)
class BoundMethod:
    receiver: Arg
    method: str


@dataclass(frozen=True, slots=True)
class Closure:
    params: tuple[str, ...]
    captures: tuple[str, ...]
    body: Block
    result: Arg


@dataclass(frozen=True, slots=True)
class Iterate:
    """An iterator consumed by the operation that receives it."""
    source: Iterator


type Arg = Const | Global | Use | FunctionRef | BoundMethod | Closure | Iterate


# --- iterators and binding targets --------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Elements:
    """`elements` of a sequence or text; `keys`, `values` or `items` of a dictionary."""
    of: Arg
    what: Literal["elements", "keys", "values", "items"] = "elements"


@dataclass(frozen=True, slots=True)
class Range:
    args: tuple[Arg, ...]


@dataclass(frozen=True, slots=True)
class Enumerate:
    source: Iterator
    start: Arg


@dataclass(frozen=True, slots=True)
class Zip:
    sources: tuple[Iterator, ...]


@dataclass(frozen=True, slots=True)
class Reversed:
    source: Iterator


@dataclass(frozen=True, slots=True)
class Everything:
    """All values of a type, for `forall` and `exists`. Nothing can go through them one by one."""
    ty: Ty


type Iterator = Elements | Range | Enumerate | Zip | Reversed | Everything


def operands(source: Iterator) -> Generator[Arg]:
    match source:
        case Elements(arg):
            yield arg
        case Range(args):
            yield from args
        case Enumerate(inner, start):
            yield from operands(inner)
            yield start
        case Zip(sources):
            for inner in sources:
                yield from operands(inner)
        case Reversed(inner):
            yield from operands(inner)
        case Everything():
            pass


def borrowed(args: Iterable[Arg]) -> Generator[Use]:
    """The places that operands borrow or take over. A lambda borrows whole variables, which are not among them."""
    for arg in args:
        match arg:
            case Use(mode=mode) if mode != "copy":
                yield arg
            case BoundMethod(receiver):
                yield from borrowed((receiver,))
            case Iterate(source):
                yield from borrowed(operands(source))
            case _:
                pass


@dataclass(frozen=True, slots=True)
class Bind:
    name: str
    mutable: bool
    span: Span | None = field(default=None, compare=False)


type Target = Bind | None | tuple[Target, ...]      # None: `_`


# --- right-hand sides -----------------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Load:
    arg: Arg


@dataclass(frozen=True, slots=True)
class Op:
    """A builtin operation. The last arguments belong to the keywords in `names`.

    `asserts`: a failure is an obligation, not an exception that a handler can catch.
    """
    name: str
    args: tuple[Arg, ...]
    names: tuple[str, ...] = ()
    asserts: bool = False


@dataclass(frozen=True, slots=True)
class Call:
    """A call of a module function, with one argument per parameter.

    `asserts`: it raises nothing, either by its contract or because that is an obligation here. Not for a method that can be verified
    as a part of this one: what fails there can be an exception of this function.
    """
    function: str
    args: tuple[Arg, ...]
    asserts: bool = False


@dataclass(frozen=True, slots=True)
class Each:
    """`gather_all`: one call for every element of a comprehension, which has the arguments that differ.

    An argument `i` is the component `i` of the element, or the element itself if no other argument differs.
    `reads` are the variables that the elements refer to while the calls run.
    """
    function: str
    elements: Comprehension
    args: tuple[Arg | int, ...]
    reads: tuple[Arg, ...]
    asserts: bool = False


@dataclass(frozen=True, slots=True)
class Child:
    call: Call | Each | Gather
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Gather:
    """All arguments of all children are evaluated before the first child runs. Then every child runs to its end."""
    children: tuple[Child, ...]


@dataclass(frozen=True, slots=True)
class CallValue:
    """A call of a `Callable` parameter."""
    name: str
    args: tuple[Arg, ...]


@dataclass(frozen=True, slots=True)
class Build:
    """A new tuple, list, set, dict (keys and values alternate) or record."""
    kind: str
    args: tuple[Arg, ...]


@dataclass(frozen=True, slots=True)
class Clause:
    """`for target in source if condition...`, with the statements that compute the source and conditions."""
    before: Block
    target: Target
    source: Iterator
    conditions: tuple[tuple[Block, Arg], ...]


@dataclass(frozen=True, slots=True)
class Comprehension:
    kind: Literal["list", "dict"]
    clauses: tuple[Clause, ...]
    body: Block
    parts: tuple[Arg, ...]              # the element, or the key and the value


@dataclass(frozen=True, slots=True)
class Old:
    """`old(...)`: the statements and the operand are evaluated in the state at the entry of the function."""
    before: Block
    arg: Arg


type Value = Load | Op | Call | Each | Gather | CallValue | Build | Comprehension | Old


# --- patterns -------------------------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class AnyPattern:
    pass


@dataclass(frozen=True, slots=True)
class LiteralPattern:
    value: int | bool | str | Member | None


@dataclass(frozen=True, slots=True)
class TuplePattern:
    parts: tuple[Pattern, ...]


@dataclass(frozen=True, slots=True)
class ClassPattern:
    """`whole` is matched against the value itself, as in `int(x)`."""
    name: str
    fields: tuple[tuple[str, Pattern], ...]
    whole: Pattern


@dataclass(frozen=True, slots=True)
class BindPattern:
    target: Bind
    inner: Pattern


@dataclass(frozen=True, slots=True)
class OrPattern:
    options: tuple[Pattern, ...]


type Pattern = AnyPattern | LiteralPattern | TuplePattern | ClassPattern | BindPattern | OrPattern


# --- statements -----------------------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Let:
    """Assign to a name. None discards the value."""
    target: str | None
    value: Value
    span: Span = field(compare=False)
    ty: Ty = field(default=UNKNOWN, compare=False)      # the type of the value


@dataclass(frozen=True, slots=True)
class Unpack:
    targets: tuple[Target, ...]
    arg: Arg
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Probe:
    """Fail as an index operation does if the place does not exist."""
    place: Place
    asserts: bool
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Reached:
    """A change through a name for a part follows. The name still refers to the part, so the place exists."""
    name: str
    place: Place
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Again:
    """Read a name for a part from its place, after a change of the object that it is a part of."""
    name: str
    place: Place
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Store:
    place: Place
    arg: Arg
    asserts: bool
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Swap:
    first: Place
    second: Place
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class If:
    condition: Arg
    then: Block
    orelse: Block
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class While:
    """`views`: names from before the loop for parts of what a round changes."""
    test: Block
    condition: Arg
    ghost: Ghost | None
    body: Block
    span: Span = field(compare=False)
    views: tuple[Again, ...] = ()


@dataclass(frozen=True, slots=True)
class For:
    """`done` is the name under which specifications see the elements already consumed.

    `counter` is the variable that counts the rounds, if there is one: invariants see the number of the coming round.
    `element` is the place of the element if a round changes it. The last index is a variable of the loop.
    """
    target: Target
    source: Iterator
    ghost: Ghost | None
    body: Block
    span: Span = field(compare=False)
    done: str = field(default="", compare=False)
    counter: str | None = field(default=None, compare=False)
    views: tuple[Again, ...] = ()
    element: Element | None = None


@dataclass(frozen=True, slots=True)
class Element:
    """The variable `name` of a loop refers to the element of `of` at `at`, an index or a key."""
    name: str
    of: Place
    at: str

    @property
    def place(self) -> Place:
        return self.of.then(At(Use(Place(self.at))))


@dataclass(frozen=True, slots=True)
class Case:
    pattern: Pattern
    test: Block
    guard: Arg | None
    body: Block


@dataclass(frozen=True, slots=True)
class Match:
    subject: Arg
    cases: tuple[Case, ...]
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Handler:
    classes: tuple[str, ...]
    name: str | None
    body: Block


@dataclass(frozen=True, slots=True)
class Try:
    body: Block
    handlers: tuple[Handler, ...]
    orelse: Block
    final: Block
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Raise:
    """None raises the exception being handled again."""
    exception: str | None
    args: tuple[Arg, ...]
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Return:
    arg: Arg
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Assert:
    condition: Arg
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Unreachable:
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Break:
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Continue:
    span: Span = field(compare=False)


@dataclass(frozen=True, slots=True)
class Ghost:
    """Specification statements, kept as source. `names` maps the local names in scope to BIR names."""
    statements: tuple[ast.stmt, ...] = field(compare=False)
    names: tuple[tuple[str, str], ...]
    span: Span = field(compare=False)


type Statement = (Let | Unpack | Probe | Reached | Again | Store | Swap | If | While | For | Match | Try | Raise | Return | Assert
                  | Unreachable | Break | Continue | Ghost)
type Block = tuple[Statement, ...]


@dataclass(frozen=True, slots=True)
class Param:
    name: str
    mode: Literal["ro", "mut", "own"]
    mutable: bool


@dataclass(frozen=True, slots=True)
class FunctionBody:
    name: str
    params: tuple[Param, ...]
    body: Block


@dataclass(frozen=True, slots=True)
class Formula:
    """A specification expression."""
    before: Block
    arg: Arg
    text: str
    span: Span = field(compare=False)
    names: Mapping[str, str] = field(compare=False, repr=False)
    parts: tuple[ast.expr, ...] = field(compare=False, repr=False)      # what it is a conjunction of
