# Language reference

Version 0.2. This page says what the language has and what it means. For a first contact read the [README](../README.md);
`sibon rules CODE` explains a single diagnostic; [limits.md](limits.md) lists what is missing.

Sibon runs on CPython 3.12 or newer. `sibon check` assumes that the program runs on the version of Python that runs the checker.

## Modules

The first line of a Sibon module is `# sibon: 2027`. Files without that line are ordinary Python and are not checked.

On Python 3.12 and 3.13, if an annotation refers to a name defined later or to the class being defined, put
`from __future__ import annotations` after the module docstring and before other imports. It postpones evaluation
without changing what Sibon checks.

The top level has imports, type aliases (`type Row = tuple[int, ...]`, `type Table[K, V] = dict[K, list[V]]`), classes, functions and constants. A list or a
dictionary there is read-only: it has the type `Sequence[T]` or `Mapping[K, V]`, also if its annotation says `list[T]`, and its
parts are immutable. Write `frozenset({...})` for a set.

A Sibon module can import:

- names from other Sibon modules, absolute or relative: `from shop.money import Price`, `from .money import Price`;
- `sibon`, `sibon.aio`, `annotated_types`, `bisect`, `collections` (only `defaultdict` and `deque`), `collections.abc`, `dataclasses`, `enum`, `heapq`, `typing`.

All other libraries are imported inside the body of a `@trusted` function.

## Types

| type | values |
|---|---|
| `int`, `bool`, `str`, `None` | as in Python; a `bool` is not an `int` here |
| `tuple[T, ...]`, `tuple[A, B]` | immutable sequences and fixed tuples |
| `list[T]`, `dict[K, V]`, `set[K]` | mutable containers |
| `frozenset[K]` | immutable set |
| a frozen data class | an immutable record |
| a data class that is not frozen, a class with an `__init__` | an object with one owner |
| a class with base `Enum` | its members |
| `A \| B`, `A \| None` | one of several types that differ at run time; also written `Union[A, B]` and `Optional[A]` |
| `Annotated[int, Ge(0)]` | the values that also satisfy the condition (`Ge`, `Gt`, `Le`, `Lt`, `MinLen`, `MaxLen`) |
| `Literal["r", "w"]` | one of the listed values, all `int` or all `str` |
| `UserId = NewType("UserId", int)` | an `int` or `str` that is not mixed up with others |

A value of an annotation with a condition, or of a `Literal`, is an ordinary `int` or `str`; that it satisfies the condition
is proved. A `match` on a `Literal` therefore ends with `case _: assert False`. `UserId(n)` makes a value of a `NewType`,
which can be used as an `int`, but no `int` as a `UserId`.

Dictionary keys, set elements and the fields of frozen classes have immutable types.

These are for parameters only:

| annotation | the function |
|---|---|
| `list[T]` | reads the argument |
| `Mut[list[T]]` | changes the argument, and the caller sees it |
| `Own[list[T]]` | takes the argument over; the caller cannot use it afterwards |
| `Sequence[T]`, `Mapping[K, V]` | reads a list or tuple, or a dict |
| `Callable[[A, B], R]` | calls the argument |

Every parameter and result has an annotation, and so has a field of a data class. A local variable gets its type from its
first value. If that is `[]`, `{}`, `set()` or `None`, the type is what the function does with the variable: `out = []` with
`out.append(1)` is a `list[int]`, and `best = None` with `best = x` an `int | None`. If the uses do not show one type, the
variable needs an annotation: `xs: list[int] = []`. A name keeps one type.

`defaultdict` from `collections` needs an annotation, and its default is `0`, `""`, `False` or an empty container:

```python
# sibon: 2027
from collections import defaultdict


def by_length(words: list[str]) -> dict[int, list[str]]:
    groups: defaultdict[int, list[str]] = defaultdict(list)
    for w in words:
        groups[len(w)].append(w)
    return dict(groups)
```

- `d[k]` adds the key if it is missing, also if a program only reads it, and the checker knows that. Use `d.get(k, 0)` to look.
- So `d[k]` stands where Python evaluates it first, as in `n += d[k]`, `if d[a] < d[b]:` and `d[k].append(x)`, but not after
  `and` or in the test of a `while`. In a loop or a comprehension over `d` itself, `d[k]` is always possible.
- A `defaultdict` is not a `dict` for the checker, because code that expects a `KeyError` would not get one. `dict(d)` converts it.

`deque` from `collections` has the methods of a list except `sort`, and `popleft` and `appendleft`. Like in Python it is not equal to a list and has no
slices, so contracts say `list(self.jobs)[1:]`. There is no `maxlen`, `rotate` or `extendleft`.
- In contracts `d[k]` adds nothing, so the key has to be there.

### Records and objects

```python
# sibon: 2027
from __future__ import annotations

from dataclasses import dataclass, field, replace

from sibon import SPEC, ensures, invariant, mutating, old, requires


@dataclass(frozen=True)
class Point:
    x: int
    y: int

    def shifted(self, dx: int) -> Point:
        if SPEC:
            ensures(lambda p: p.x == self.x + dx and p.y == self.y)
        return replace(self, x=self.x + dx)


@dataclass
class Stack:
    limit: int
    items: list[int] = field(default_factory=list)

    @invariant
    def fits(self) -> bool:
        return len(self.items) <= self.limit

    @mutating
    def push(self, x: int) -> None:
        if SPEC:
            requires(len(self.items) < self.limit)
            ensures(self.items == old(self.items) + [x])
        self.items.append(x)
```

A method only reads `self`, unless it is `@mutating`. An `@invariant` holds for every object that a caller can see.
It is part of the specification: it can use `@ghost` functions, and executable code cannot call it.
Each one can rely on those above it, inherited ones first. So `self.width > 0` comes before an invariant that divides by `self.width`.
Creating an object has to establish it, and every change has to keep it. A `@mutating` method may break it for a while,
but it must hold again when the method calls something with `self`, and at the end.

In a loop that changes `self`, the checker finds out which ones hold before every round. The others have to be restored after the loop:

```python
# sibon: 2027
from dataclasses import dataclass, field

from sibon import invariant, mutating


@dataclass
class Basket:
    items: list[int] = field(default_factory=list)
    total: int = 0

    @invariant
    def added(self) -> bool:
        return self.total == sum(self.items)

    @mutating
    def halve(self) -> None:
        for i in range(len(self.items)):
            self.items[i] //= 2
        self.total = sum(self.items)        # until here `added` was false
```

A method without a contract is different: another method can call it on `self` while an invariant is broken, and it can leave one broken. Its body counts as
a part of that method then. A public one also has to be right on its own, because anybody can call it. A private one, such as `_close(self, day)`, does not if
only such methods use it: then its errors are theirs, and an exception that it raises can be one that they declare. This works for methods that do not call
themselves. With a contract, or for another object, the rule above applies.

A class can also have an `__init__` instead of `@dataclass`. The fields are what it assigns:

```python
# sibon: 2027
from sibon import SPEC, ensures, invariant, raises


class Account:
    def __init__(self, owner: str, balance: int = 0) -> None:
        if SPEC:
            raises(ValueError, balance < 0)
            ensures(self.owner == owner and self.balance == balance)
        if balance < 0:
            raise ValueError("negative balance")
        self.owner = owner
        self.balance = balance
        self.history: list[int] = []

    @invariant
    def solvent(self) -> bool:
        return self.balance >= 0
```

- Every way through `__init__` has to give every field a value. The invariants have to hold at its end.
- A field needs an annotation, there or in the body of the class, unless its value shows the type: a parameter, a literal, a
  comparison, `len(...)`, `Account(...)`, arithmetic, or a list, tuple, set, `sorted(...)` or copy of such values: `[0] * size`.
- Until `__init__` ends there is no object: it can use the fields that have a value, but not call a method or pass `self` on.
- Callers know only the contract. Its `ensures` is about `self`, and `old(self.x)` has no meaning.
- Python would compare such objects by identity, so `==`, `in`, `list.index` and `replace` are rejected for them and for
  everything that contains them. Compare the fields, or use `@dataclass`.
- Such a class has no base, no subclasses and no type parameters.

A `@property` is a method that takes only `self` and changes nothing. A `@classmethod` or a `@staticmethod` is called with the
class: `Queue.of(3)`. `Self` from `typing` is the class itself. These decorators go above the others.

A class can define `__len__`, `__getitem__`, `__contains__`, `__str__`, `__repr__`, `__neg__`, `__lt__` and the other
orderings, and `__add__` and the other binary operators. They only read `self`. `a + b` calls the method of `a`, and `x += y` means
`x = x + y`. `__len__` has to return at least 0. A class cannot define `__eq__`: objects are equal if their fields are.

A class can have one base, a data class or an abstract class of the same module:

```python
# sibon: 2027
from abc import ABC, abstractmethod
from dataclasses import dataclass

from sibon import SPEC, ensures


class Shape(ABC):
    @abstractmethod
    def area(self) -> int:
        if SPEC:
            ensures(lambda r: r >= 0)

    def fits(self, limit: int) -> bool:
        return self.area() <= limit


@dataclass(frozen=True)
class Square(Shape):
    side: int

    def area(self) -> int:
        return self.side * self.side
```

As a type, `Shape` means any of its subclasses, and itself if it is not abstract. All of them are known, because they are in one
module, so a call of `shape.area()` is proved for each class. An inherited method is proved again for every class that has it:
`fits` appears as `Square.fits`. A method takes over the contract of the one that it overrides. If it has a contract of its own,
the `ensures` of the overridden method still apply. Invariants are inherited and cannot be overridden, and neither can fields.
There is no `super()`. A class with a base has at most one of `__lt__` and `__gt__`, and one of `__le__` and `__ge__`, because
for `a < b` Python can ask `b.__gt__(a)` first.

The same works for a union of classes: if all of them have a method or a field `name`, `x.name` needs no test.

### Enums, unions and `match`

```python
# sibon: 2027
from dataclasses import dataclass
from enum import Enum

from sibon import SPEC, ensures, requires


class Unit(Enum):
    GRAM = "g"
    KILO = "kg"


@dataclass(frozen=True)
class Weight:
    amount: int
    unit: Unit


@dataclass(frozen=True)
class Pieces:
    count: int


type Quantity = Weight | Pieces


def grams(q: Quantity, per_piece: int) -> int:
    if SPEC:
        requires(per_piece >= 0)
        ensures(lambda r: r == q.count * per_piece if isinstance(q, Pieces) else True)
    match q:
        case Weight(amount, Unit.GRAM):
            return amount
        case Weight(amount, Unit.KILO):
            return amount * 1000
        case Pieces(count):
            return count * per_piece
```

An Enum class can have methods, and `x is Unit.GRAM` means the same as `x == Unit.GRAM`.

A `match` covers every case; a missing one is an error. `isinstance(x, C)` and `x is not None` narrow a type.

### Generic functions and classes

```python
# sibon: 2027
from collections.abc import Callable

from sibon import SPEC, done, ensures, invariant


def count_if[T](xs: list[T], keep: Callable[[T], bool]) -> int:
    if SPEC:
        ensures(lambda r: r == sum(1 for x in xs if keep(x)))
        ensures(lambda r: 0 <= r <= len(xs))
    n = 0
    for x in xs:
        if SPEC:
            invariant(n == sum(1 for y in done(xs) if keep(y)))
            invariant(0 <= n <= len(done(xs)))
        if keep(x):
            n += 1
    return n
```

A type parameter stands for any immutable type without `None`. `T: Hashable` allows dictionary keys and set elements of
type `T`. The function is proved once, for all types.

```python
# sibon: 2027
from dataclasses import dataclass, field

from sibon import SPEC, ensures, invariant, mutating, old


@dataclass
class Stack[T]:
    items: list[T] = field(default_factory=list[T])
    count: int = 0

    @invariant
    def counted(self) -> bool:
        return self.count == len(self.items)

    @mutating
    def push(self, x: T) -> None:
        if SPEC:
            ensures(self.items == old(self.items) + [x])
        self.items.append(x)
        self.count += 1


def two() -> Stack[str]:
    if SPEC:
        ensures(lambda s: s.items == ["a", "b"])
    s = Stack[str]()
    s.push("a")
    s.push("b")
    return s
```

A generic data class is proved once too. `Stack[str]()` says what `T` is. It can be left out if the arguments or the
expected type say it: `Stack(["a"], 1)`, `s: Stack[str] = Stack()`. `isinstance` and `match` use the bare name, `Stack`.
Python does not keep the type arguments of an object, so `Stack[int] | Stack[str]` is an error.

## Ownership

Every mutable value has one owner. This is what makes a proof about values true for Python's references.

- `ys = xs` hands the list over. After that, `xs` cannot be used. `ys = clone(xs)` makes a second list.
- `row = grid[i]`, `row = d.setdefault(k, [])` and the variable of `for row in grid:` are names for a part. `row.append(x)` changes
  the part where it is, if the function may change `grid`. A part cannot be stored elsewhere or returned, see
  below for private functions.
- A parameter without `Mut` or `Own` belongs to the caller. It can be read, but not changed, stored or returned.
- After `grid.pop()`, `grid[i] = []` or `del d[k]`, a name for a part may refer to something that the container no longer has. It
  cannot be used until it is assigned again.
- A name that is assigned on two paths, as in `if c: row = grid[1]`, can only be read where the paths have met. The same holds for
  the variables of `zip`. Change the element through its full path: `grid[i].append(x)`.
- A loop can change the elements that it goes over, but not add or remove any. Loop over `tuple(xs)` for that.
- One call cannot get the same value twice if it changes one of them.

## Statements and expressions

A condition can be a `bool`, an `int`, a `str` or a container, or an object that may be `None`, with Python's meaning: `if xs:` asks
whether the list has elements. `a or b` and `a and b` give one of their operands, as in `name or "nobody"`. Four cases are rejected
(`C413`): `int | None` and `bool | None`, because `if amount:` mixes up `None` and 0 (`amount or 0` is fine), objects of a class with
`__len__`, values of a type parameter, and objects that are always true. In contracts, `@ghost` functions and invariants every
condition is a `bool`, so that a reader sees what is meant.

Assignment, `if`, `while`, `for`, `match`, `try`, `raise`, `return`, `break`, `continue`, `assert`, `pass`; conditional
expressions, comprehensions, comparison chains in one direction or of `==`, f-strings of `str` and `int`, lambdas as arguments.

- Before a call that changes an argument, its statement reads only variables and constants. `out.append(queue.popleft())`,
  `return n - xs.pop()` and `total += xs.pop()` are accepted; `xs[0] - xs.pop()` is not, and neither is such a call in the test of a
  `while`, in an `assert`, or after `and`. Fields such as `self.out` can be read before a method of a list, dictionary, set or `deque`,
  but not before a function or method of the program, which could put another object there.
- `a, b = parts` also unpacks a list, a text or a `tuple[T, ...]` of immutable parts. That there are as many parts as names has to be
  proved, or `ValueError` handled.
- `d.setdefault(k, []).append(x)` and `row = d.setdefault(k, [])` refer to the list in the dictionary.
- A function cannot return a part of an object, except a private one that only looks it up: `def _shelf(self, n): return self.shelves[n]`.
  A call of it on `self` or another parameter, with names and constants as arguments, means `self.shelves[n]`. It is proved as a part of its callers.
- A function can be passed by name, as in `sorted(names, key=self.weight)`. If it can raise or has a precondition, it has to be proved that
  it does not fail for the values that it gets there.
- The value that `for`, `except` or `case` gives a name ends with the block. The name can be used again after an assignment.
- Stars can stand in displays: `[*xs, x]`, `(name, *pair)`, `{*a, *b}`, `{**d, key: value}`. Like `xs.copy()` they require immutable elements.
  There are none in calls, parameters and targets.
- `row[1:]` of a `tuple[str, int, int]` is a `tuple[int, int]`, so the bounds have to be literals.
- `assert` is executed by Python, and has to be proved. `raise AssertionError(...)` means `assert False`: it has to be proved
  that the program does not get there.
- `zip` needs `strict=True`. Loops have no `else`. The only slice with a step is `[::-1]`, a reversed copy.
  Like other slices it requires immutable elements.
- `<` compares two tuples of the same types, or a tuple with a longer one that begins with the same types: `(day,) < (day, name)`.
- The order of a set does not exist: loop over `sorted(s)`.
- `d.keys()` is a set for `| & - ^`, `<=` and `==`, as in `wanted - d.keys()`.

## Operations

There is no other builtin function or method.

- Functions: `abs all any chr dict divmod enumerate frozenset int isinstance len list max min ord range reversed set
  sorted str sum tuple zip`; `replace` from `dataclasses`; `defaultdict` and `deque` from `collections`;
  `bisect bisect_left bisect_right insort insort_left insort_right` from `bisect`; `heapify heappop heappush` from `heapq`; `clone` and `trace` from `sibon`.
- `int`: `+ - * // % ** & | ^ ~ << >>`, never `/`.
- `list`: `append clear copy count extend index insert pop remove reverse sort`, `del xs[i]`, `del xs[a:b]`, and `xs[a:b] = ys` with immutable elements.
  `tuple`: `count index`.
- `deque`: the same without `sort`, with `appendleft popleft`; `pop` takes no index.
- `dict`: `clear copy get items keys pop setdefault update values`, `|`, and `del d[k]`.
- `set`: `add clear copy discard remove update`; `set` and `frozenset`: `difference intersection isdisjoint issubset
  issuperset symmetric_difference union` and `| & - ^ <=`.
- `str`: `capitalize casefold center count endswith find index isalnum isalpha isascii isdecimal isdigit isidentifier
  islower isnumeric isspace isupper join ljust lower lstrip partition removeprefix removesuffix replace rfind rindex
  rjust rpartition rsplit rstrip split splitlines startswith strip swapcase title upper zfill`.

`bisect_left(xs, x)` and the others take a list or a tuple and a value, without `lo`, `hi` and `key`. In a list of
tuples the value can be the first part of one: `bisect_left(rows, (day,))` is where the rows of `day` begin. State that
the list is in order as `xs == sorted(xs)`:

```python
# sibon: 2027
from bisect import bisect_right, insort

from sibon import SPEC, ensures, invariant, mutating


class Prices:
    """What something costs, from each day on."""

    def __init__(self) -> None:
        self.days: list[int] = []
        self.prices: dict[int, int] = {}

    @invariant
    def in_order(self) -> bool:
        return self.days == sorted(self.days) and all(day in self.prices for day in self.days)

    @mutating
    def change(self, day: int, price: int) -> None:
        if day not in self.prices:
            insort(self.days, day)
        self.prices[day] = price

    def on(self, day: int) -> int | None:
        """The price that was set last."""
        if SPEC:
            ensures(lambda r: r is not None or all(d > day for d in self.days))
        i = bisect_right(self.days, day)
        return self.prices[self.days[i - 1]] if i > 0 else None
```

`heappush(heap, x)`, `heappop(heap)` and `heapify(xs)` work on a list of `int`, `str` or fixed tuples of them. `is_heap(xs)` from `sibon` says in a
specification that a list is a heap, so that its first element is the least. In most programs nobody has to write it: a list that a loop changes only
with these functions stays a heap, and for a field of a class the checker finds the invariant.

```python
# sibon: 2027
from heapq import heappop, heappush

from sibon import SPEC, ensures, mutating, old, raises


class Kitchen:
    """Orders by the time at which they have to be ready."""

    def __init__(self) -> None:
        self.orders: list[tuple[int, str]] = []

    @mutating
    def order(self, time: int, dish: str) -> None:
        heappush(self.orders, (time, dish))

    @mutating
    def most_urgent(self) -> tuple[int, str]:
        if SPEC:
            raises(LookupError, len(self.orders) == 0)
            ensures(lambda r: r in old(self.orders) and all(r <= other for other in old(self.orders)))
        if not self.orders:
            raise LookupError
        return heappop(self.orders)
```

Where the other elements are in the list is not part of what is known about a heap. Compare heaps as `sorted(a) == sorted(b)`.

The other searches take an optional start and end. `splitlines` takes no argument. The fill of `ljust`, `rjust` and `center` has to
be one character, and that needs a proof.

An f-string field can have a format: `f"{n:+08d}"`, `f"{n:,}"`, `f"{n:_x}"`, `f"{name:·^10.5}"`. It is literal, with fill,
alignment and width. An `int` also takes `+`, zero padding, `,` or `_`, and one of `d x X o b`; a `str` takes a precision.
`!r` and `=` are not part of the language.

## Exceptions

A `raise` statement needs no declaration. The checker finds out which exceptions leave a function, also through calls, and `sibon check` and
`sibon contracts` list them. An operation that can fail, such as `prices[name]`, needs a proof that it does not, a handler, or a `raises` clause.

A function without parameters, such as an example or a test, does not pass on what its calls raise: an exception there is an error.

A rule is a function outside classes that returns nothing and has an `assert`. An exception that leaves it without a `raises` clause says
nothing about its `Mut` arguments: earlier calls in the rule may have changed them. The exception can also be one that the contract of a called
function declares.

A function without parameters has only one run. If the checker cannot prove it otherwise, it runs the function, and an end without an error is the proof.

A `raises` clause is a promise about an exception, for example when it is raised. Callers have to deal with it: they handle the exception, prove
that it is not raised, or declare it too. With or without a clause, nothing has changed when an exception is raised.

```python
# sibon: 2027
from sibon import SPEC, ensures, raises


class Unknown(Exception):
    pass


def price_of(prices: dict[str, int], name: str) -> int:
    if SPEC:
        raises(Unknown, name not in prices)
        ensures(lambda r: r == prices[name])
    if name not in prices:
        raise Unknown()
    return prices[name]


def price_or_zero(prices: dict[str, int], name: str) -> int:
    if SPEC:
        ensures(lambda r: r == (prices[name] if name in prices else 0))
    try:
        return price_of(prices, name)
    except Unknown:
        return 0
```

`raises(E, condition)` says that `E` is raised if the condition holds at the call, and only then. If the conditions of several clauses hold, or
something else is wrong with the arguments too, one of the exceptions is raised. `raises(E)` says that it can
be raised. Either way nothing has changed then, see [What stays the same](#what-stays-the-same). Programs can raise their own exception classes, `ValueError`, `TypeError`, `KeyError`, `IndexError`,
`LookupError`, `ZeroDivisionError`, `NotImplementedError` and `RuntimeError`. `LookupError` in a handler or in `raises` also
means `KeyError` and `IndexError`.

An exception class can have another one without fields as its base, also from another module: `class NotFound(AppError)` or
`class ConfigError(ValueError)`. Then `except AppError` and `raises(AppError)` include `NotFound`, as in Python.

They cannot catch `MemoryError`, `OverflowError`, `RecursionError` and the like; a run that ends with one of these is outside
every contract. `except RuntimeError` would catch `RecursionError`, so it is an error too.

## Capabilities

A function reaches the world outside only through a parameter whose class is a capability. The class says what the host
has to implement; its methods have a contract and no body.

```python
# sibon: 2027
from typing import Protocol

from sibon import SPEC, Capability, Mut, ensures, mutating, raises, requires


class Down(Exception):
    pass


class Store(Capability, Protocol):
    def read(self, key: str) -> int:
        if SPEC:
            requires(key != "")
            raises(Down)
            ensures(lambda n: n >= 0)
        raise NotImplementedError

    @mutating
    def write(self, key: str, value: int) -> None:
        if SPEC:
            requires(key != "" and value >= 0)
            raises(Down)
        raise NotImplementedError


def add(store: Mut[Store], key: str, n: int) -> int:
    if SPEC:
        requires(key != "" and n >= 0)
        raises(Down)
        ensures(lambda r: r >= n)
    before = store.read(key)
    store.write(key, before + n)
    return before + n
```

- Every call can give another answer, also for equal arguments. A proof uses only the contract, which is an assumption.
- A method with `@mutating` needs `Mut[Store]`, so two parts of a program cannot use it at the same time.
- A capability can only be passed on. It cannot be stored, returned, copied or created. Its methods take and return
  immutable values.
- Before a call with an effect, its statement reads only variables and constants, as with a call that changes an argument.
  Specifications cannot contain one.

A contract can say which calls a function makes. `calls(store.write)` is a tuple of the calls of this method through this
parameter since the function started, in their order, with the ones that raised and the ones that other functions made.
Each has `args`, `ok`, and the `result`, which is `None` if the call raised.

```python
# sibon: 2027
from typing import Protocol

from sibon import SPEC, Capability, Mut, calls, done, ensures, invariant, mutating, raises


class Unavailable(Exception):
    pass


class Mail(Capability, Protocol):
    @mutating
    def send(self, to: str, text: str) -> None:
        if SPEC:
            raises(Unavailable)
        raise NotImplementedError


def notify(mail: Mut[Mail], to: str, attempts: int) -> bool:
    if SPEC:
        ensures(len(calls(mail.send)) <= max(0, attempts))
        ensures(all(c.args == (to, "ready") for c in calls(mail.send)))
        ensures(lambda sent: sent == any(c.ok for c in calls(mail.send)))
    for _ in range(attempts):
        if SPEC:
            invariant(len(calls(mail.send)) == len(done(range(attempts))))
            invariant(all(not c.ok and c.args == (to, "ready") for c in calls(mail.send)))
        try:
            mail.send(to, "ready")
        except Unavailable:
            continue
        return True
    return False
```

- `calls(...)` belongs in `ensures`, in `then=`, and in invariants and proofs. At the start of a function it is empty.
- A caller knows about the calls of a function only what the contract of the function says, on return and in `then=`.
- To prove that one thing happens before another, write `assert` between them: `assert len(calls(log.write)) == 1`.
- The calls of functions that run together in `gather` are in an unknown order after the ones before it.

The host is ordinary Python: any object with these methods. `guarded` from `sibon.guard` also checks its answers against
the contract.

## Async

```python
# sibon: 2027
from typing import Protocol

from sibon import SPEC, Capability, ensures, raises
from sibon.aio import gather, gather_all


class Down(Exception):
    pass


class Http(Capability, Protocol):
    async def get(self, url: str) -> str:
        if SPEC:
            raises(Down)
        raise NotImplementedError


async def size(http: Http, url: str) -> int:
    if SPEC:
        raises(Down)
        ensures(lambda n: n >= 0)
    body = await http.get(url)
    return len(body)


async def sizes(http: Http, urls: list[str]) -> list[int]:
    if SPEC:
        raises(Down)
        ensures(lambda r: len(r) == len(urls) and all(n >= 0 for n in r))
    return await gather_all((size(http, u) for u in urls), limit=8)


async def compare(http: Http, a: str, b: str) -> bool:
    if SPEC:
        raises(Down)
    x, y = await gather(size(http, a), size(http, b))
    return x > y
```

A coroutine is awaited at once, or written directly in `gather` or `gather_all`. There are no tasks to keep.

- `gather(f(x), g(y))` runs a fixed number of calls and returns a tuple. `gather_all(f(x) for x in xs)` returns a list;
  `limit` bounds how many run at the same time.
- All arguments are evaluated before the first call starts, and need a proof that they raise nothing.
- The calls cannot share a value that one of them changes. That is why the order in which they run does not matter, and
  a proof reads them one after the other.
- If calls fail, the others still run to their end. Then the exception of the first one in the order of the text is raised.
- An async function can be cancelled at each `await`. A run that ends like that is outside every contract.

## Specifications

Specifications are inside `if SPEC:`. Python skips these blocks, because `SPEC` is `False`.

| clause | place | meaning |
|---|---|---|
| `requires(P)` | start of a function | callers prove `P`, the body may use it |
| `ensures(P)`, `ensures(lambda r: P)` | start of a function | `P` holds after a normal return; `r` is the result |
| `raises(E, P)` | start of a function | see above |
| `decreases(m, ...)` | start of a function or a loop | the measure gets smaller, so it ends |
| `invariant(P)` | start of a loop | `P` holds before every round and after the last one |

In them, `old(e)` is the value of `e` at the call, `done(xs)` the elements that a `for` loop has finished, `calls(c.m)`
the calls of a method of a capability so far,
`implies(P, Q)` an implication, and `all(...)` and `any(...)` quantify over a collection or a range. `same(a, b)` is stronger than `a == b`:
the keys of all dictionaries in the two values also have the same order. The other words belong to the language, but a program can have a function `same` if it
does not import that one.

`forall(T, lambda x: P)` and `exists(T, lambda x: P)` quantify over all values of a type. Runs of the function try some of them: they
can find a counterexample to a `forall`, but not show that it holds, and `guarded` stops a call whose `requires` no run can
decide. If a collection or a range will do, prefer `all` and `any`.

```python
# sibon: 2027
from sibon import SPEC, Mut, ensures, forall, implies, old


def set_key(d: Mut[dict[str, int]], key: str, value: int) -> None:
    if SPEC:
        ensures(d[key] == value)
        ensures(forall(str, lambda k: implies(k != key, (k in d) == (k in old(d)) and d.get(k, 0) == old(d).get(k, 0))))
    d[key] = value
```

A `while` loop needs `decreases`, unless its test shows what gets smaller, as in `while i < len(xs)`. A recursive function needs it only if its arguments do not get smaller by themselves:
parts of a record, `xs[1:]` and `n - 1` are recognized. The measure of a tree, a list or a text is the number of its parts.
A value of type `T` has no measure, because a generic function is proved once for all types.

What a round of a `for` loop finds out about values that the loop does not change is known for all finished rounds, so a
search needs no invariant:

```python
# sibon: 2027
from sibon import SPEC, ensures


def index_of(xs: list[int], wanted: int) -> int | None:
    if SPEC:
        ensures(lambda r: wanted not in xs if r is None else xs[r] == wanted and wanted not in xs[:r])
    for i in range(len(xs)):
        if xs[i] == wanted:
            return i
    return None
```

An expression that several clauses use can get a name above them:

```python
# sibon: 2027
from sibon import SPEC, Mut, ensures, old, raises


def drop_last(xs: Mut[list[int]]) -> int:
    if SPEC:
        before = old(xs)
        ensures(lambda r: before == xs + [r])
        ensures(len(xs) == len(before) - 1)
        raises(IndexError, len(xs) == 0)
    if len(xs) == 0:
        raise IndexError()
    return xs.pop()
```

The name stands for the expression, in the state that each clause speaks about. It is not a variable, and nothing else in
the function or the module can have the same name.

### What stays the same

If an exception leaves a function, `self` and the `Mut` arguments are as they were before the call. (An `Own` argument is gone in any case.) That has to be proved, and
callers know it. A function that does leave something behind says what, in `then=`. `then=True` promises nothing.

After a call, the fields of an object that the function and the functions it calls never assign or change are the same. Callers know
that without a clause, and `sibon contracts` prints it: `...  # changes only self.log, self.stock`. If a new version of the function changes
another field, `sibon contracts --against` shows it. For a `@trusted` function, only its contract is known.

If a function does not call itself, callers can use what its body does. The checker first tries what the contract says, and looks at the body
if that is not enough. So a rule about several operations needs no contracts:

```python
# sibon: 2027
from sibon import Mut, mutating


class Seats:
    def __init__(self, free: int) -> None:
        self.free: int = free
        self.taken: dict[str, int] = {}

    @mutating
    def take(self, name: str, count: int) -> None:
        if name in self.taken or not 0 < count <= self.free:
            raise ValueError(name)
        self.free -= count
        self.taken[name] = count

    @mutating
    def give_back(self, name: str) -> None:
        if name not in self.taken:
            raise KeyError(name)
        self.free += self.taken.pop(name)


def giving_back_undoes_taking(seats: Mut[Seats], name: str, count: int) -> None:
    free = seats.free
    seats.take(name, count)
    assert seats.free == free - count
    seats.give_back(name)
    assert seats.free == free
```

Write `ensures` where a function has a loop, or where callers should not depend on how it works: then they know only the contract.

The contract has to say the rest: what happens to the parts that change.

```python
# sibon: 2027
from dataclasses import dataclass, replace

from sibon import SPEC, ensures, mutating, old, raises


@dataclass
class Store:
    stock: dict[str, int]
    log: list[str]
    name: str

    @mutating
    def add(self, sku: str, n: int) -> None:
        if SPEC:
            raises(ValueError, n <= 0)
            ensures(self.stock == old(self.stock) | {sku: old(self.stock).get(sku, 0) + n})
        if n <= 0:
            raise ValueError
        self.stock[sku] = self.stock.get(sku, 0) + n
        self.log.append(sku)
```

Callers know that `name` is the same, that only one key of `stock` has another value, and that nothing has changed after `ValueError`.
Nothing says what happens to `log`.

A contract can also compare with the old object in which some parts are replaced: `self == replace(old(self), stock=self.stock)`. Outside of
specifications, `replace` of an object with mutable fields is rejected (`S425`), because the two objects would share them.

### Proof steps

Other `if SPEC:` blocks help the checker: `assert P` proves `P` and then uses it, a call of a lemma adds what the lemma
ensures, and new variables can hold ghost values. Such a variable keeps its value when the program changes the object later.
`assume(P)` is not proved. The checker counts it as an assumption.

```python
# sibon: 2027
from sibon import SPEC, ensures, ghost, invariant, lemma, requires


@ghost
def triangle(n: int) -> int:
    if SPEC:
        requires(n >= 0)
    return 0 if n == 0 else n + triangle(n - 1)


@lemma
def closed_form(n: int) -> None:
    if SPEC:
        requires(n >= 0)
        ensures(2 * triangle(n) == n * (n + 1))


def sum_to(n: int) -> int:
    if SPEC:
        requires(n >= 0)
        ensures(lambda r: r == triangle(n))
        closed_form(n)
    return n * (n + 1) // 2
```

A `@ghost` function exists only for specifications. A `@lemma` is a function whose contract is a theorem and whose body is
the proof. The checker does the induction by itself: it knows the theorem for all arguments with a smaller `decreases`. If that is
not enough, the lemma can call itself for the arguments that matter, such as `closed_form(n - 1)`.

To prove something for every element, write a loop. After this one, the checker knows
`all(2 * triangle(k) == k * (k + 1) for k in range(n))`:

```
if SPEC:
    for k in range(n):
        closed_form(k)
```

## A class and its model

What a class should do is often easiest to say with a program: the simplest class that does the same, without an index, a cache or a counter.
`@implements` makes that class the contract of the other one.

```python
# sibon: 2027
from sibon import implements, invariant, mutating


class Queue:
    """Jobs that wait, the oldest first."""

    def __init__(self) -> None:
        self.jobs: list[str] = []

    def __len__(self) -> int:
        return len(self.jobs)

    @mutating
    def add(self, job: str) -> None:
        if job in self.jobs:
            raise ValueError(job)
        self.jobs.append(job)

    @mutating
    def take(self) -> str:
        if not self.jobs:
            raise IndexError
        return self.jobs.pop(0)


@implements(Queue)
class FastQueue:
    """The jobs from `start` on wait, so that `take` has nothing to move."""

    def __init__(self) -> None:
        self.jobs: list[str] = []
        self.start = 0

    @invariant
    def inside(self) -> bool:
        return 0 <= self.start <= len(self.jobs)

    def _queue(self) -> Queue:
        queue = Queue()
        queue.jobs = self.jobs[self.start:]
        return queue

    def __len__(self) -> int:
        return len(self.jobs) - self.start

    @mutating
    def add(self, job: str) -> None:
        if job in self.jobs[self.start:]:
            raise ValueError(job)
        self.jobs.append(job)

    @mutating
    def take(self) -> str:
        if self.start == len(self.jobs):
            raise IndexError
        self.start += 1
        return self.jobs[self.start - 1]
```

Nothing else has to be written. For every call, `FastQueue` has to raise the same exceptions as `Queue`, return the same, and stand for the same queue
afterwards. The one method that returns the model, here `_queue`, says which queue an object stands for. If `add` looked for `job` in all of `self.jobs`:

```
queues.py:48:5: refuted FastQueue.add/raises#1: ValueError is raised only if `Queue.add` raises it
    fastqueue = FastQueue(); fastqueue.add('b'); fastqueue.take(); fastqueue.add('b'): raises ValueError('b')
```

Callers of `FastQueue` know what they know about `Queue`, so rules are proved from the model. The invariants of the class and lemmas are still yours to write.

The model is an ordinary class, a data class for example, and can be in another module. Its methods

- refuse with `raise`, and before they change anything. An error that Python raises by itself counts too: `return self.prices[name]` refuses an unknown name
  with a `KeyError`, and `self.jobs.pop()` an empty list with an `IndexError`. In the other class such an error is a refusal if the method of the model can
  raise the same, and has to be excluded otherwise;
- have no `raises` or `requires`, and no `try`. A method can call others, as long as those refuse nothing after a change. A call that refuses something
  runs each time its statement does, so it is not behind `and` or in a `case ... if`;
- can have `for` loops. One that looks for a reason to refuse, `for row in rows: if ...: raise ...`, is a condition. Any other is compared round by round
  with the loop over the same elements in the other class, whatever its variables are called, and one that only collects or adds up is the same as the
  comprehension or `sum`. A proof cannot follow a `while` loop of a model, and `sibon test` can.

`sibon contracts` shows for each method which exceptions it can raise. Both classes have the same public methods, with the same parameters, defaults and results,
and the same special methods. What is compared:

| | |
|---|---|
| exceptions | exactly the class, and the fields if the program defines the exception; not what `ValueError(...)` and other builtin ones are given |
| results | also the order of the keys of dictionaries, as `same` does |
| the object | as the model sees it, after the constructor and after each method that changes something |
| not compared | fields that callers read without a method, `__repr__`, static methods and class methods, time and memory |

If the model does not fit, or something is not covered yet, such as a base class, `Mut` parameters, capabilities or async methods, `sibon check` says so (`S141`).

## Contracts that say too little

A proof shows that a function does what its contract says, and no more. `sibon test` therefore also looks for other outcomes that
the contract allows for the same arguments:

```
limiter.py:17:5: the contract of Limiter.left allows another outcome
    Limiter.left(Limiter(limit=0, used=0)): returns 0; the contract also allows 1
```

Sometimes that is right, for example if any of several positions will do. Otherwise a clause is missing. Results, changed
arguments and what is left behind by an exception are compared. If the function uses capabilities, the other outcome is one for the
same calls and answers. The exit code stays 0. Outcomes are shown only when no run fails, for three functions at a time. Functions whose
names start with `_` are left out, except special methods such as `__len__`: their contracts only have to be enough for the callers in the module. `--fn NAME` shows the
outcome for one function, and `--json` has all of them. A function that a contract calls is not reported, because its body is a definition.
There is no search if the result depends on a `@trusted` function, and the output says so.

If a function has no `ensures`, only the absence of errors is proved. `sibon check` names these functions and does not count them as proved,
and the last record of `--json` names them too (`bare`). The exit code stays 0.

## What a person has to read

A proof takes the place of reading a body, but nobody can prove that a contract is the right one. `sibon contracts FILE` prints the
module without the bodies that are proved:

```
def total(items: tuple[Item, ...]) -> Cents:
    if SPEC:
        ensures(lambda r: r == sum(i.price * i.count for i in items))
    ...
```

It keeps the bodies that nothing checks (`@trusted`), those with an `assume`, and those that a contract depends on. `...  # relies on
read` says that the proof uses the contract of a trusted function. Imported Sibon modules are printed too. Private functions that no
contract calls are left out.

`sibon contracts --against main FILE` prints what is different from a git revision, and exits with 1 if anything is. After a change
that is only meant to touch bodies, it prints nothing.

## Verdicts

`sibon check FILE` exits with 0 if everything in the file, and everything that it relies on, is proved.
`@trusted` functions and `assume` are listed and do not change the exit code; with `--json` the `status` in the last record is
`proved` only if there are none and no file was skipped. With `--fast` it checks
only syntax, types and ownership.

| verdict | meaning |
|---|---|
| `proved` | every obligation holds for all arguments, given the functions it calls |
| `refuted` | the call that is shown breaks the contract in Python |
| `unproved` | not proved, and no call was found that fails |
| `unknown` | the solver reached its limit |
| `contradictory` | no arguments satisfy the contract, or no result can satisfy a trusted one |
| `trusted` | the contract is an assumption |
| `unsupported` | the verifier does not cover a construct |

For everything that is not proved, the checker runs the function and looks for a call that fails. If a class has an `__init__`, it also
makes objects as a program would, with its constructor and public methods. Such a counterexample can be pasted into a test:

```
rota.py:42:13: refuted Rota.assign/raises#2: SkillError is not declared by `raises`
    rota = Rota(); rota.employee('a', set()); rota.shift('a', 'b', 0, 4); rota.assign('a', 'a'): raises SkillError('a')
```

If only an object with other values in its fields fails, the output shows this object and says that no calls were found that lead to
it. Methods have to work for every object that satisfies the invariants of its class, so an `@invariant` that excludes the object is missing.

`sibon check` and `sibon test` show the counterexamples first that calls of public functions lead to. As long as there are any, they only name the functions with
other open goals; `--fn NAME` shows everything about one function.

For a goal without a counterexample, `--fn` also shows which parts of a conjunction are open, and the clauses, branches, invariants and assertions that are known at
that point. What a call promises is written in terms of the caller, so that it can be copied into an `assert`:

```
$ sibon check --fn between steps.py
steps.py:20:27: unproved between/postcondition#1: r >= 0 and total(k) + r == total(n) and total(r) >= r
    open: r >= 0
    open: total(r) >= r
    the other 1 of 3 parts are proved
    known here:
      19: requires 0 <= k <= n
      22: total(k) <= total(n)   (on some paths)
```

Here `r >= 0` is open because the call in line 22 is in a branch. A fact that is itself without a proof is marked as open, and the output names the goals whose proofs
use such a fact.

The checker finds common invariants of classes with an `__init__` by itself: that a key which a field stores is a key of another field, and that numbers are
positive or below a counter. It guesses them from the types of the fields, drops the ones that are false after some calls, and proves that the constructor
and all methods keep the rest. `sibon check --suggest` lists the ones that the proofs of a file use:

```text
plan.py: `all(x0.room in self.rooms for x0 in self.talks.values())` holds for every Plan
```

A function in another module that changes such an object has to keep these invariants too, as if they were written.
With `--json`, `reached` in a counterexample is `true`, `false`, or `null` if there was no such search.

For `unproved` and `unknown`, `sibon check --suggest` looks for clauses that are missing: invariants and measures of
the loops, and postconditions of the functions that are called.

```
search.py:12:1: add to this loop: decreases(len(xs) - i)
search.py:12:1: add to this loop: invariant(wanted not in xs[:i])
    the checker proves these, and with them find
```

It guesses from the text of the loop and of the contract, and prints only what it has proved.

Without `--suggest`, the checker makes the same guesses for loops, but tries them only for a few rounds. If a function is
proved with them, its verdict is `proved`, the last line of the output counts it, and `--json` shows the clauses that the proof
used (`inferred`). `--suggest` leaves out the ones that are not needed, which takes longer. The checker never adds a
precondition, a postcondition or an exception, so what a person has to read is always in the file.

The solver's answers are kept in `~/.cache/sibon` (or `SIBON_CACHE_DIR`), and a question that was answered before is not asked
again. The key is the whole question with the version of Z3, so a change of the code, of the checker or of Z3 asks again.
Whoever can write to that file can make a function look proved. Use `--no-cache` where that matters, such as in CI.

A proof of `f` uses the contracts of the functions that `f` calls. `sibon check FILE` therefore also proves what the file
needs from the modules that it imports. With `--fn f` it proves only `f`, and `f is proved if these functions are: g` names the rest.

## Ordinary Python on either side

```python
# sibon: 2027
from sibon import SPEC, ensures, raises, trusted


@trusted
def read_amount(text: str) -> int:
    if SPEC:
        ensures(lambda r: r >= 0)
        raises(ValueError)
    import json
    value = json.loads(text)
    if type(value) is not int or value < 0:
        raise ValueError(text)
    return value
```

The body of a `@trusted` function is any Python. Its contract is an assumption: the call ends, has no visible effects,
gives equal results for equal arguments, and raises nothing but the declared exceptions. Parameters and result are
immutable values. `sibon test --run-trusted` tests the contract against the real body.

Ordinary Python imports a Sibon module like any other. `guarded(f)` from `sibon.guard` checks the types and the
`requires` clauses of every call, and raises `BrokenContract` instead of making a call that no proof covers. For an async
function it does so when the coroutine starts to run. Functions that are passed as arguments are not checked.
