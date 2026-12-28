"""Programs that combine features for which the checker once proved something false.

Each contract states the result that CPython gives. Some state the value from before a change instead,
as if a view were a copy, a call had no effect, or a default still named the global.
"""
from __future__ import annotations

import asyncio
import random
from textwrap import indent
from typing import Any

HEADER = """\
# sibon: 2027
from collections.abc import Callable
from dataclasses import dataclass
from typing import Annotated, Literal
from annotated_types import Ge, Le
from sibon import SPEC, Mut, Own, decreases, ensures, invariant, lemma, mutating, old, raises, requires
from sibon.aio import gather, gather_all
"""


def block(text: str) -> str:
    return indent(text, "    ")


def choose(rng: random.Random, name: str, yes: str, no: str) -> str:
    match rng.randrange(3):
        case 0:
            return f"if flag:\n    {name} = {yes}\nelse:\n    {name} = {no}"
        case 1:
            return f"match flag:\n    case True:\n        {name} = {yes}\n    case False:\n        {name} = {no}"
        case _:
            return f"{name} = {yes} if flag else {no}"


def leave(rng: random.Random, action: str, read: str, before: str) -> str:
    exit_ = rng.choice(("normal", "normal", "normal", "normal", "raise", "finally", "return", "break", "continue"))
    if ("await " in action or "raise " in action) and exit_ in ("return", "break", "continue"):
        exit_ = "normal"
    match exit_:
        case "normal":
            return f"{action}\nreturn {read}"
        case "raise":
            return f"try:\n{block(action)}\n    raise ValueError\nexcept ValueError:\n    return {read}"
        case "finally":
            return f"observed = {before}\ntry:\n{block(action)}\n    observed = {read}\nfinally:\n    answer = observed\nreturn answer"
        case "return":
            return f"try:\n    return {before}\nfinally:\n{block(action)}"
        case _:
            loop = f"try:\n    {exit_}\nfinally:\n{block(action)}\n    answer = {read}"
            return f"answer = {before}\nfor _ in range(1):\n{block(loop)}\nreturn answer"


def sample(rng: random.Random, definitions: str, start: str, action: str, read: str, before: str, result: str = "int") -> str:
    prefix = HEADER + "\n" + definitions + "\n\n"
    async_ = "async " if "await " in action else ""
    signature = f"{async_}def f(flag: bool) -> {result}:\n"
    body = block(start + "\n" + leave(rng, action, read, before)) + "\n"
    namespace: dict[str, Any] = {"__name__": __name__}
    exec(prefix + signature + body, namespace)

    def run(flag: bool) -> int:
        value = namespace["f"](flag)
        return int(asyncio.run(value) if async_ else value)

    try:
        low, high = run(False), run(True)
    except TypeError as error:
        # A keyword-only parameter used by position has no result. Predict the positional call.
        if "positional argument" not in str(error) or "*, " not in definitions:
            raise
        exec(prefix.replace("*, ", "") + signature + body, namespace)
        low, high = run(False), run(True)
    if rng.random() < 0.45:
        exec("def initial(flag):\n" + block(start + "\nreturn " + before), namespace)
        low, high = namespace["initial"](False), namespace["initial"](True)
    expected = str(low) if low == high else f"({high} if flag else {low})"
    return prefix + signature + f"    if SPEC:\n        ensures(lambda r: r == {expected})\n" + body


def grid(rng: random.Random) -> tuple[str, str, str]:
    """Two paths to rows of the same container."""
    left = rng.choice(("0", "1", "i", "1 - i", "-1", "-2"))
    right = rng.choice(("0", "1", "i", "j", "1 - i", "i - 2", "-1"))
    start = choose(rng, "i", "0", "1") + "\nj = 1 - i\n"
    match rng.randrange(4):
        case 0:
            start += "rows = {0: [1], 1: [2, 3], -1: [4], -2: [5, 6]}"
        case 1:
            start += "rows = ([1], [2, 3])"
        case _:
            start += "rows = [[1], [2, 3]]"
    return start, f"rows[{left}]", f"rows[{right}]"


def overlap(rng: random.Random) -> str:
    start, source, target = grid(rng)
    if rng.random() < 0.5:
        start += f"\nrow = {source}"
        source = "row"
    n = rng.randint(1, 4)
    read = f"len({source})"
    kind = rng.choice(("view", "view", "method", "lambda", "append", "store", "later"))
    if kind == "append":
        return sample(rng, "", start, f"{target}.append({n})", read, read)
    if kind == "store":
        read = f"{source}[0]"
        return sample(rng, "", start, f"{target}[0] = {n}", read, read)
    if kind == "later":
        definitions = """\
def size(xs: list[int], extra: int) -> int:
    if SPEC:
        ensures(lambda r: r == len(xs) + extra)
    return len(xs) + extra
"""
        return sample(rng, definitions, start, f"seen = size({source}, {target}.pop())", "seen", f"{read} + {target}[-1]")
    observer, arg, value = "ys: list[int]", source, "len(ys)"
    if kind in ("method", "lambda"):
        observer, value = "ask: Callable[[int], int]", f"ask({n})"
        arg = f"{source}.count" if kind == "method" else f"lambda x: {source}.count(x)"
        read = f"{source}.count({n})"
    definitions = f"""\
def change(xs: Mut[list[int]], {observer}) -> int:
    if SPEC:
        ensures(xs == old(xs) + [{n}])
        ensures(lambda r: r == {value})
    xs.append({n})
    return {value}
"""
    return sample(rng, definitions, start, f"seen = change({target}, {arg})", "seen", read)


def indexed(rng: random.Random) -> str:
    start, _, _ = grid(rng)
    index = rng.choice(("p.at", "1 - p.at", "p.at - 2"))
    path = f"rows[{index}]"
    start += f"\np = Cursor(i)\nsaved = {index}"
    definitions = """\
@dataclass(slots=True)
class Cursor:
    at: int
"""
    change, effect = rng.choice((("xs.clear()", "len(xs) == 0"), ("xs.append(5)", "xs == old(xs) + [5]")))
    if rng.choice((True, False)):
        definitions += f"""
async def flip(p: Mut[Cursor]) -> None:
    if SPEC:
        ensures(p.at == 1 - old(p.at))
    p.at = 1 - p.at

async def edit(xs: Mut[list[int]]) -> None:
    if SPEC:
        ensures({effect})
    {change}
"""
        action = f"await gather(flip(p), edit({path}))"
    else:
        definitions += f"""
def edit(p: Mut[Cursor], xs: Mut[list[int]]) -> None:
    if SPEC:
        ensures(p.at == 1 - old(p.at) and {effect})
    p.at = 1 - p.at
    {change}
"""
        action = f"edit(p, {path})"
    read = "len(rows[saved])"
    return sample(rng, definitions, start, action, read, read)


def moved(rng: random.Random) -> str:
    ty, initial, row = rng.choice((("list[int]", "[n]", "xs"), ("tuple[list[int], int]", "([n], n)", "xs[0]"),
                                   ("dict[int, list[int]]", "{0: [n]}", "xs[0]")))
    start = choose(rng, "n", "2", "3") + f"\nxs = {initial}"
    needs = "\n        requires(0 in xs)" if ty.startswith("dict") else ""
    mode = rng.choice(("Own", "Own", "Mut"))
    async_ = rng.choice(("", "async "))
    effect = f"{row} == old({row}) + [7]"
    then = f", then={effect}" if mode == "Mut" else ""
    rebind = mode == "Own" and rng.choice((True, False))
    if rebind:
        result, value = ty, "xs"
        promise = f"lambda r: {row.replace('xs', 'r')} == old({row}) + [7]"
    else:
        result, value = "int", f"len({row})"
        promise = f"lambda r: r == len(old({row})) + 1"
        if mode == "Mut":
            promise += f" and {effect}"
    definitions = f"""\
{async_}def take(xs: {mode}[{ty}], fail: bool) -> {result}:
    if SPEC:{needs}
        raises(ValueError, fail{then})
        ensures({promise})
    {row}.append(7)
    if fail:
        raise ValueError
    return {value}
"""
    fail = rng.choice(("flag", "True", "False"))
    call = ("await " if async_ else "") + f"take(xs, {fail})"
    read = f"len({row})"
    target = "xs" if rebind else "size"
    success = read if rebind else rng.choice(("size", "size", read))
    failure = rng.choice(("saved", read, read))
    action = f"try:\n    {target} = {call}\n    seen = {success}\nexcept ValueError:\n    seen = {failure}"
    return sample(rng, definitions, start + f"\nsaved = {read}", action, "seen", "saved")


def children(rng: random.Random) -> str:
    start, _, target = grid(rng)
    definitions = """\
async def put(xs: Mut[list[int]]) -> None:
    if SPEC:
        ensures(xs == old(xs) + [4])
    xs.append(4)
"""
    if rng.choice((True, False)):
        name = rng.choice(("row", "rows"))
        source = "rows.values()" if "{" in start else "rows"
        definitions += """
async def size(xs: list[int]) -> int:
    if SPEC:
        ensures(lambda r: r == len(xs))
    return len(xs)
"""
        action = f"_, sizes = await gather(put({target}), gather_all(size({name}) for {name} in {source}))"
        return sample(rng, definitions, start, action, "sum(sizes)", f"sum(len(x) for x in {source})")
    # A failing child need not produce a value that satisfies the result invariant.
    valid = rng.choice(("False", "True"))
    definitions += f"""
@dataclass(frozen=True, slots=True)
class Ticket:
    @invariant
    def valid(self) -> bool:
        return {valid}

async def stop() -> None:
    if SPEC:
        raises(ValueError, True)
    raise ValueError

async def fail(xs: Mut[list[int]]) -> Ticket:
    if SPEC:
        raises(ValueError, True, then=xs == old(xs) + [4])
    xs.append(4)
    raise ValueError
"""
    other = rng.choice(("stop()", "put([1])"))
    action = f"try:\n    await gather({other}, fail({target}))\nexcept ValueError:\n    pass"
    read = f"len({target})"
    return sample(rng, definitions, start, action, read, read)


def condition(rng: random.Random, a: int, b: int) -> str:
    literal = f"Literal[{a}, {b}]"
    return rng.choice((f"Literal[{a}]", literal, f"Annotated[int, Le({a})]",
                       f"Annotated[{literal}, Ge({b})]", f"Annotated[{literal}, Le({a})]"))


def refined(rng: random.Random) -> str:
    a = rng.randint(0, 4)
    b = a + rng.randint(1, 3)
    ty = condition(rng, a, b)
    start = choose(rng, "n", str(a), str(b))
    if rng.choice((True, False)):
        result = rng.choice((ty, ty + " | None"))
        return sample(rng, "", start, "x = n", "x", str(a), result)
    width = rng.randint(2, 4)
    at = rng.randrange(1, width)
    values = [str(a)] * width
    values[at] = "n"
    start += f"\nfixed = ({', '.join(values)})"
    index = rng.choice((at, at - width))
    read = f"row[{index}] if len(row) == {width} else {a}"
    if rng.choice((True, False)):
        action = f"row: tuple[{ty}, ...] = fixed\nfor _ in range(1):\n    row = fixed"
        return sample(rng, "", start, action, read, str(a))
    definitions = f"""\
def get(row: tuple[{ty}, ...]) -> int:
    if SPEC:
        ensures(lambda r: r == ({read}))
    return {read}
"""
    return sample(rng, definitions, start, "x = get(fixed)", "x", str(a))


def defaults(rng: random.Random) -> str:
    a = rng.randint(0, 4)
    b = a + rng.randint(1, 3)
    ty = condition(rng, a, b)
    field = rng.choice(("BASE", "other"))
    start = choose(rng, "n", str(a), str(b))
    arg = rng.choice(("", "", "code=n"))
    definitions = f"BASE = {a}\n\n"
    match rng.choice(("field", "exception", "exception", "parameter")):
        case "parameter":
            star = rng.choice(("", "*, "))
            definitions += f"""\
def get({star}code: {ty} = BASE) -> int:
    if SPEC:
        ensures(lambda r: r == code)
    return code
"""
            action = f"x = get({arg})"
        case "field":
            definitions += f"""\
@dataclass(slots=True)
class Entry:
    {field}: int = {b}
    code: {ty} = BASE
"""
            action = f"x = Entry({arg}).code"
        case _:
            definitions += f"""\
@dataclass(eq=False)
class Problem(Exception):
    {field}: int = {b}
    code: {ty} = BASE
"""
            action = f"try:\n    raise Problem({arg})\nexcept Problem as error:\n    x = error.code"
    return sample(rng, definitions, start, action, "x", "BASE")


def callback(rng: random.Random) -> str:
    start = choose(rng, "n", "1", "3")
    kind = rng.choice(("named", "method", "method", "lambda", "mutating", "receiver"))
    star = rng.choice(("*, ", ""))
    definitions = ""
    before = "n"
    if kind == "lambda":
        arg = "lambda x: x + n"
    elif kind == "named":
        definitions = f"""\
def add({star}x: int) -> int:
    if SPEC:
        ensures(lambda r: r == x + 1)
    return x + 1
"""
        arg = "add"
    else:
        start += "\nc = Cell(n)"
        definitions = """\
@dataclass(slots=True)
class Cell:
    value: int
"""
        if kind == "receiver":
            async_ = rng.choice(("async ", ""))
            definitions += f"""
    {async_}def get({star}self: Cell) -> int:
        if SPEC:
            ensures(lambda r: r == self.value)
        return self.value
"""
            action = "y = " + ("await " if async_ else "") + "c.get()"
            return sample(rng, definitions, start, action, "y", "c.value")
        if kind == "mutating":
            definitions += """
    @mutating
    def add(self, x: int) -> int:
        if SPEC:
            ensures(self.value == old(self.value) + x)
            ensures(lambda r: r == self.value)
        self.value += x
        return self.value
"""
        else:
            definitions += f"""
    def add(self, {star}x: int) -> int:
        if SPEC:
            ensures(lambda r: r == self.value + x)
        return self.value + x
"""
        arg, before = "c.add", "c.value"
    use = rng.choice(("apply", "sorted", "gather"))
    if use == "sorted":
        action, read = f"ys = sorted([n, 2], key={arg})", "ys[0]"
    else:
        async_ = "async " if use == "gather" else ""
        definitions += f"""
{async_}def apply(g: Callable[[int], int], x: int) -> int:
    if SPEC:
        ensures(lambda r: r == g(x))
    return g(x)
"""
        if use == "gather":
            action, read = f"ys = await gather_all(apply({arg}, i) for i in range(1, 3))", "ys[0]"
        else:
            action, read = f"y = apply({arg}, n)", "y"
    if kind == "mutating":
        read = before
    return sample(rng, definitions, start, action, read, before)


def another_type(rng: random.Random) -> str:
    """A generic lemma or method that uses itself, often for another type. If its recursion has no end, what it says is
    false, and then `f` does not return what its contract says."""
    ends = rng.random() < 0.3
    step = rng.choice(("n - 1", "n // 2")) if ends else rng.choice(("n + 1", "n + 100", "n"))
    least = rng.choice((1, 5))
    says = f"n >= {least}" if ends else "n < 0"
    stop = f"if n // 2 < {least}:\n    return\n" if ends else ""
    x = rng.choice(("x", "-1", "n", '"abc"', "(n, n)", "Box(n)", "Box(x)"))
    measure = rng.choice(("", "", "", "\n    decreases(n)", "\n    decreases((x,), n)"))
    definitions = HEADER + """

@dataclass(frozen=True, slots=True)
class Box[T]:
    v: T
"""
    start = rng.choice(("0", "True", '"a"', "(1, 2)"))
    method = rng.random() < 0.4
    if method:
        x, measure = x.replace("(x)", "(self.v)") if x != "x" else "self.v", measure.replace("(x,)", "(self.v,)")
    contract = f"if SPEC:\n    requires(n >= {least}){measure}\n    ensures("
    if method:
        stop = stop.replace("return", "return 0")
        body = f"{contract}lambda r: r == 0 and {says})\n{stop}return Box({x}).g({step})\n"
        definitions += "\n" + block("def g(self, n: int) -> int:\n" + block(body))
        use = f"assert Box({start}).g({least}) == 0"
    else:
        first = rng.random() < 0.7
        body = f"{contract}{says})\n{stop}g({f'{x}, {step}' if first else f'{step}, {x}'})\n"
        definitions += f"\n\n@lemma\ndef g[T]({'x: T, n: int' if first else 'n: int, x: T'}) -> None:\n" + block(body)
        use = f"g({f'{start}, {least}' if first else f'{least}, {start}'})"
    result = 0 if ends else 1
    return definitions + f"\n\ndef f() -> int:\n    if SPEC:\n        ensures(lambda r: r == {result})\n        {use}\n    return 0\n"


def program(rng: random.Random) -> str:
    return rng.choice((overlap, overlap, indexed, moved, moved, children, refined, refined, defaults, callback, callback, another_type, another_type))(rng)
