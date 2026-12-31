"""The names that Sibon programs import.

Apart from ``trace`` and ``clone``, everything in this module is inert at run time. Specification code lives only inside
``if SPEC:`` blocks; ``SPEC`` is always False under CPython, so those blocks never execute and
cost one global load and one branch. Static tools (the Sibon checker, pyright, mypy) are
configured to treat ``SPEC`` as True and therefore analyse the blocks fully.

Calling a specification function at run time is a bug in the caller (spec code outside an
``if SPEC:`` block), so each one fails loudly instead of silently returning a value.
"""
from __future__ import annotations

from collections import deque
from collections.abc import Callable, Coroutine, Iterable
from dataclasses import dataclass, fields, is_dataclass
from types import NoneType
from typing import Annotated, Any, NoReturn, Protocol, cast, overload

__all__ = [
    "SPEC", "Mut", "Own", "Capability", "requires", "ensures", "raises", "decreases", "diverges", "invariant", "assume",
    "prove", "reveal", "nonlinear", "compute", "bitvector",
    "old", "implies", "same", "is_heap", "forall", "exists", "done", "calls", "Call", "trace", "clone",
    "mutating", "implements", "ghost", "lemma", "trusted", "opaque", "transparent",
]

SPEC: bool = False


class _MutMarker:
    """Marks a parameter as an exclusive, mutable borrow for the duration of the call."""


class _OwnMarker:
    """Marks a parameter as taking ownership: the argument is moved and dead in the caller."""


type Mut[T] = Annotated[T, _MutMarker]
type Own[T] = Annotated[T, _OwnMarker]


def _spec_only(name: str) -> NoReturn:
    raise AssertionError(f"sibon.{name} is specification code and must appear inside `if SPEC:`")


# --- contract clauses (first statements of a function body, inside `if SPEC:`) -----------------

def requires(condition: bool, /) -> None:
    """Precondition. Callers must prove it; the body may assume it."""
    _spec_only("requires")


def ensures(post: bool | Callable[[Any], bool], /) -> None:
    """Postcondition on normal return. Pass ``lambda r: ...`` to name the result."""
    _spec_only("ensures")


def raises(
    exception: type[BaseException],
    when: bool | None = None,
    /,
    *,
    then: bool | Callable[[Any], bool] = True,
) -> None:
    """Declares an exception that may escape.

    With `when`: the exception escapes only if `when` held on entry, and if `when` held on
    entry the function does not return normally. Without `when`: it may escape at any time.
    `then` is the postcondition on that exit (state of ``Mut`` parameters; ``lambda e: ...``
    names the exception object).
    """
    _spec_only("raises")


def decreases(*measure: object) -> None:
    """Termination measure (lexicographic), for a recursive function or a loop.

    An integer counts itself, and any other value the number of its parts, so ``decreases(tree)`` allows calls for its
    subtrees. A recursive function without a measure uses all its parameters.
    """
    _spec_only("decreases")


def diverges() -> None:
    """The function may run forever (a server loop). It is then checked for partial correctness
    only, cannot be used in specifications, and every caller must declare ``diverges()`` too."""
    _spec_only("diverges")


# --- proof statements ----------------------------------------------------------------------------

@overload
def invariant(condition: bool, /) -> None: ...
@overload
def invariant[F: Callable[[Any], bool]](method: F, /) -> F: ...
def invariant(arg: Any, /) -> Any:
    """Loop invariant (first statements of a loop body), or ``@invariant`` on a class method."""
    if callable(arg):
        setattr(arg, "__sibon_invariant__", True)
        return arg
    _spec_only("invariant")


def assume(condition: bool, /) -> None:
    """Unproved assumption. Always recorded in the trust ledger."""
    _spec_only("assume")


class _Strategy:
    def __init__(self, name: str) -> None:
        self.name = name


nonlinear = _Strategy("nonlinear")   # nonlinear integer arithmetic, in an isolated query
compute = _Strategy("compute")       # evaluate closed terms with the reference interpreter
bitvector = _Strategy("bitvector")   # bounded integers as bit-vectors, in an isolated query


def prove(condition: bool, /, *, by: _Strategy) -> None:
    """Like ``assert`` in a proof block, but discharged by a named strategy in its own query."""
    _spec_only("prove")


def reveal(function: Callable[..., Any], /) -> None:
    """Make the body of an ``@opaque`` function visible for the rest of this proof block."""
    _spec_only("reveal")


# --- specification expressions -------------------------------------------------------------------

def old[T](value: T, /) -> T:
    """Value of an expression over ``Mut``/``Own`` parameters on entry to the function."""
    _spec_only("old")


def implies(antecedent: bool, consequent: bool, /) -> bool:
    """Logical implication; `consequent` only needs to be well defined when `antecedent` holds."""
    _spec_only("implies")


def same[T](left: T, right: T, /) -> bool:
    """Whether two values are equal, and all dictionaries in them have their keys in the same order. ``==`` ignores that order."""
    _spec_only("same")


def is_heap(items: list[Any], /) -> bool:
    """Whether ``heapq`` can work with the list: ``items[k] <= items[2*k+1]`` and ``items[k] <= items[2*k+2]`` for all ``k``."""
    _spec_only("is_heap")


def forall[T](domain: type[T], predicate: Callable[[T], bool], /) -> bool:
    """Whether the predicate holds for all values of a type: ``forall(int, lambda n: ...)``. Prefer ``all(... for ...)`` for a range or a
    collection: Python can evaluate it, and for this one it can only find counterexamples."""
    _spec_only("forall")


def exists[T](domain: type[T], predicate: Callable[[T], bool], /) -> bool:
    """Whether the predicate holds for some value of a type: ``exists(int, lambda k: n == 2 * k)``. Prefer ``any(... for ...)`` for a range or
    a collection."""
    _spec_only("exists")


@overload
def done(iterable: str, /) -> str: ...  # type: ignore[overload-overlap]
@overload
def done[T](iterable: Iterable[T], /) -> tuple[T, ...]: ...
def done(iterable: Iterable[Any], /) -> Any:
    """Inside a ``for`` loop: the elements of `iterable` consumed by earlier iterations. For a text, its prefix."""
    _spec_only("done")


@dataclass(frozen=True, slots=True)
class Call[*Args, Result]:
    """A call of a method of a capability. `ok` is false if it raised, and then `result` is None."""
    args: tuple[*Args]
    result: Result | None
    ok: bool


@overload
def calls[*Args, Result](method: Callable[[*Args], Coroutine[Any, Any, Result]], /) -> tuple[Call[*Args, Result], ...]: ...
@overload
def calls[*Args, Result](method: Callable[[*Args], Result], /) -> tuple[Call[*Args, Result], ...]: ...
def calls(method: Any, /) -> Any:
    """The calls of a method of a capability parameter since the function started, in their order: ``calls(http.get)``.
    The ones made by other functions that got the capability count too, and so do the ones that raised."""
    _spec_only("calls")


# --- debugging -----------------------------------------------------------------------------------

def trace(*values: object) -> None:
    """Debug output to stderr. Not part of a program's meaning: the checker treats it as a no-op.

    It must therefore never raise an ordinary exception, whatever it is given. Formatting can
    fail (``str(10**4300)`` exceeds CPython's integer digit limit; stderr can be closed), so
    every such failure is swallowed here.
    """
    import sys
    try:
        print(*values, file=sys.stderr)
    except Exception:
        try:
            print("<sibon.trace: value could not be printed>", file=sys.stderr)
        except Exception:
            pass


# --- copying -------------------------------------------------------------------------------------

def clone[T](value: T, /) -> T:
    """An independent copy of a mutable value. In the value semantics this is the identity
    function; at run time it is a deep copy, so the result shares no mutable state with `value`.
    Two parts of the result do not share any either, unlike after ``copy.deepcopy``. That matters
    only if ordinary Python passes in such a value.

    Not available on a type that contains a capability: a capability stands for an external
    resource, and copying the object does not copy the resource."""
    return cast(T, _copied(value))


def _copied(value: Any) -> Any:
    cls = cast(Any, type(value))
    if cls is list:
        return [_copied(item) for item in value]
    if cls is deque:
        return deque(_copied(item) for item in value)
    if cls is dict:
        return {key: _copied(item) for key, item in value.items()}
    if cls is tuple:
        return tuple([_copied(item) for item in value])
    if cls is set:
        return set(value)                       # the elements are values
    if cls in (int, bool, str, NoneType, frozenset) or is_dataclass(cls) and getattr(cls, "__dataclass_params__").frozen:
        return value                            # a frozen record has only values in it
    import copy
    if not is_dataclass(cls):
        return copy.deepcopy(value)
    result = copy.copy(value)
    for part in fields(cls):
        setattr(result, part.name, _copied(getattr(value, part.name)))
    return result


# --- capabilities --------------------------------------------------------------------------------

class Capability(Protocol):
    """Marker base for capability protocols: ``class Http(Capability, Protocol)``.

    Every method of a capability is an effect: its result is not a function of its arguments, so
    it is never callable in specifications. A plain method is a stateless effect; its contract
    may mention only its arguments and result, and it can be called through a shared borrow, so
    concurrent children may hold the capability together; its implementation must tolerate
    overlapping calls. A ``@mutating`` method may also depend on and change the capability's
    state, and needs ``Mut``. An implementation keeps the receiver mode of the method it implements.
    """


# --- declaration markers (identity at run time) --------------------------------------------------

def mutating[F: Callable[..., Any]](method: F, /) -> F:
    """The method may change ``self`` (Swift's ``mutating func``). Others borrow ``self`` read-only."""
    return method


def implements[C: type](model: type, /) -> Callable[[C], C]:
    """The class behaves like ``model``, a simple class with the same public methods: the same exceptions, results and order of iteration.

    One method of the class returns the model that an object stands for, such as ``def model(self) -> Stock: return Stock(self.count)``."""
    def unchanged(cls: C) -> C:
        return cls
    return unchanged


def ghost[F: Callable[..., Any]](function: F, /) -> F:
    """Specification-only function: may use non-executable constructs, callable only from spec code."""
    return function


def lemma[F: Callable[..., None]](function: F, /) -> F:
    """A ghost function whose contract is a theorem and whose body is its proof."""
    return function


def trusted[F: Callable[..., Any]](function: F, /) -> F:
    """The contract is assumed, the body is not checked. Always recorded in the trust ledger."""
    return function


def opaque[F: Callable[..., Any]](function: F, /) -> F:
    """Callers see only the contract, never the body, even for a loop-free pure function."""
    return function


def transparent[F: Callable[..., Any]](function: F, /) -> F:
    """Other modules may unfold the body of this loop-free pure function. Without it, callers
    outside the defining module see only the contract unless they ``reveal`` the function."""
    return function
