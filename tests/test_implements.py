"""`@implements(Model)`: a class with the exceptions, results and objects of another, simpler class."""
from pathlib import Path

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.stages import check, prove, run_contracts
from sibon.tool.vc.verify import Report

QUEUE = '''\
# sibon: 2027
"""Jobs, the oldest first."""
from __future__ import annotations

from sibon import implements, invariant, mutating


class Queue:
    def __init__(self, limit: int) -> None:
        if limit < 1:
            raise ValueError(limit)
        self.limit = limit
        self.jobs: list[str] = []
        self.done = 0

    @invariant
    def bounded(self) -> bool:
        return len(self.jobs) <= self.limit

    def __len__(self) -> int:
        return len(self.jobs)

    def __contains__(self, job: str) -> bool:
        return job in self.jobs

    @property
    def free(self) -> int:
        return self.limit - len(self.jobs)

    def first(self) -> str:
        if not self.jobs:
            raise LookupError
        return self.jobs[0]

    def _check(self, job: str) -> None:
        match job:
            case "":
                raise ValueError("empty")
            case _:
                pass
        if job in self.jobs:
            raise KeyError(job)

    @mutating
    def add(self, job: str) -> int:
        self._check(job)
        if len(self.jobs) >= self.limit:
            raise IndexError
        self.jobs.append(job)
        return len(self.jobs)

    @mutating
    def take(self) -> str:
        job = self.first()
        self.jobs = self.jobs[1:]
        self.done += 1
        return job

    @mutating
    def swap(self, job: str) -> tuple[str, int]:
        if job == "" or job in self.jobs or len(self.jobs) == 0:
            raise ValueError(job)
        old = self.take()
        size = self.add(job)
        return old, size


'''

RING = '''\
@implements(Queue)
class Ring:
    """The jobs from `start` on."""

    def __init__(self, limit: int) -> None:
        if limit < 1:
            raise ValueError(limit)
        self.limit = limit
        self.jobs: list[str] = []
        self.start = 0

    @invariant
    def inside(self) -> bool:
        return 0 <= self.start <= len(self.jobs) <= self.start + self.limit and self.limit >= 1

    def _queue(self) -> Queue:
        queue = Queue(self.limit)
        queue.jobs = self.jobs[self.start:]
        queue.done = self.start
        return queue

    def __len__(self) -> int:
        return len(self.jobs) - self.start

    def __contains__(self, job: str) -> bool:
        return job in self.jobs[self.start:]

    @property
    def free(self) -> int:
        return self.limit - (len(self.jobs) - self.start)

    def first(self) -> str:
        if self.start == len(self.jobs):
            raise LookupError
        return self.jobs[self.start]

    @mutating
    def add(self, job: str) -> int:
        if job == "":
            raise ValueError("empty")
        if job in self.jobs[self.start:]:
            raise KeyError(job)
        if len(self.jobs) - self.start >= self.limit:
            raise IndexError
        self.jobs.append(job)
        return len(self.jobs) - self.start

    @mutating
    def take(self) -> str:
        if self.start == len(self.jobs):
            raise LookupError
        self.start += 1
        return self.jobs[self.start - 1]

    @mutating
    def swap(self, job: str) -> tuple[str, int]:
        if job == "" or job in self.jobs[self.start:] or len(self) == 0:
            raise ValueError(job)
        old = self.take()
        self.jobs.append(job)
        return old, len(self)
'''


def reports(text: str) -> dict[str, Report]:
    src = SourceFile("program.py", text)
    assert not check(src)
    return {r.function: r for r in prove(src)}


def open_goals(text: str) -> dict[str, list[str]]:
    return {name: [o.goal.text for o in r.open] for name, r in reports(text).items() if r.verdict != "proved"}


def problems(text: str) -> list[tuple[str, str]]:
    return [(d.code, d.message) for d in check(SourceFile("program.py", text))]


def changed(text: str, old: str, new: str) -> str:
    assert text.count(old) == 1
    return text.replace(old, new)


def test_a_ring_is_a_queue() -> None:
    found = reports(QUEUE + RING)
    assert {r.verdict for r in found.values()} == {"proved"}
    assert not any("%" in name for name in found)
    assert {"Ring.__init__", "Ring.__len__", "Ring.free", "Ring.swap", "Queue.swap"} <= found.keys()


@pytest.mark.parametrize("old, new, method, goal", [
    ("        self.start += 1\n        return self.jobs[self.start - 1]", "        self.start += 1\n        return self.jobs[0]",
     "Ring.take", "the result is that of `Queue.take`"),
    ("        self.jobs.append(job)\n        return len(self.jobs) - self.start", "        return len(self.jobs) - self.start + 1",
     "Ring.add", "the object is as after `Queue.add`"),
    ("            raise KeyError(job)\n", "            raise ValueError(job)\n", "Ring.add", "ValueError is raised only if `Queue.add` raises it"),
    ("            raise IndexError\n", "            raise RuntimeError\n", "Ring.add", "RuntimeError is never raised by `Queue.add`"),
    ('        if job == "":\n            raise ValueError("empty")\n', "", "Ring.add", "ValueError is raised if `Queue.add` raises it"),
    ("return self.limit - (len(self.jobs) - self.start)", "return self.limit - len(self.jobs)", "Ring.free", "the result is that of `Queue.free`"),
    ("        return len(self.jobs) - self.start\n\n    def __contains__", "        return len(self.jobs)\n\n    def __contains__",
     "Ring.__len__", "the result is that of `Queue.__len__`"),
    ("return job in self.jobs[self.start:]", "return job in self.jobs", "Ring.__contains__", "the result is that of `Queue.__contains__`"),
    ("        self.start = 0\n", '        self.start = 1\n        self.jobs.append("")\n', "Ring.__init__", "the object is as after `Queue(...)`"),
])
def test_another_behaviour_is_refuted_from_the_constructor_on(old: str, new: str, method: str, goal: str) -> None:
    report = reports(QUEUE + changed(RING, old, new))[method]
    assert report.verdict == "refuted"
    found = {o.goal.text: o.example.call for o in report.open if o.example is not None}
    assert goal in found and "Ring(limit=" not in found[goal]           # calls of public methods lead there


def test_a_projection_that_hides_changes_proves_nothing() -> None:
    constant = changed(RING, "        queue.jobs = self.jobs[self.start:]\n        queue.done = self.start\n", "")
    assert {"Ring.add", "Ring.take", "Ring.first", "Ring.__len__"} <= open_goals(QUEUE + constant).keys()


def test_an_error_in_the_model_is_shown_once_and_there() -> None:
    model = changed(QUEUE, "        if job in self.jobs:\n            raise KeyError(job)\n\n    @mutating\n    def add", '''\

    def second(self) -> str:
        return self.jobs[0] + str(9 // self.done)

    @mutating
    def add''')
    ring = changed(RING, "    @mutating\n    def add", "    def second(self) -> str:\n        return self.jobs[self.start] + str(9 // self.start)\n\n    @mutating\n    def add")
    report = reports(model + ring)["Queue.second"]
    assert report.verdict == "refuted" and [o.goal.text for o in report.open] == ["9 // self.done"]


def test_runs_compare_a_class_with_its_model() -> None:
    wrong = changed(RING, "        self.start += 1\n        return self.jobs[self.start - 1]", "        self.start += 1\n        return self.jobs[0]")
    outcomes = run_contracts(SourceFile("program.py", QUEUE + wrong))
    assert not any("%" in name for name in outcomes)
    assert [name for name, o in outcomes.items() if o.failures and "swap" not in name] == ["Ring.take"]
    assert not any(o.loose for name, o in outcomes.items() if name.startswith("Ring."))


# --- what does not fit ---------------------------------------------------------------------------------------------------

@pytest.mark.parametrize("old, new, message", [
    ("    def _queue(self) -> Queue:", "    def _queue(self, n: int) -> Queue:", "needs one method that says which `Queue` an object stands for"),
    ("    def first(self) -> str:", "    def _first(self) -> str:", "`Queue` has a method `first`, and `Ring` has not"),
    ("    @property\n    def free", "    def free", "`Ring.free` and `Queue.free` need the same parameters, defaults and result"),
    ("    def add(self, job: str) -> int:", "    def add(self, name: str) -> int:\n        job = name", "`Ring.add` and `Queue.add` need the same parameters"),
    ("    def __init__(self, limit: int) -> None:", "    def __init__(self, limit: int = 3) -> None:", "`Ring(...)` and `Queue(...)` need the same parameters"),
    ("    def __len__(self) -> int:", "    def last(self) -> int:\n        return 0\n\n    def __len__(self) -> int:",
     "`Queue` has no method `last`; add it there, or call it `_last` if nobody else needs it"),
    ("@implements(Queue)", "@implements(Ring)", "takes the name of another class"),
    ("@implements(Queue)", "@implements(int)", "takes the name of another class"),
    ("@implements(Queue)", "@implements(Queue)\n@implements(Queue)", "`Ring` implements more than one model"),
])
def test_a_class_that_does_not_fit(old: str, new: str, message: str) -> None:
    [(code, text)] = problems(QUEUE + changed(RING, old, new))
    assert code == "S141" and message in text


def test_a_class_that_does_not_fit_has_clauses_of_its_own() -> None:
    ring = changed(RING, "    def first(self) -> str:\n", "    def first(self) -> str:\n        if SPEC:\n            requires(len(self.jobs) > self.start)\n")
    [(code, text)] = problems(changed(QUEUE, "import implements", "import SPEC, implements").replace("mutating\n\n", "mutating, requires\n\n", 1) + ring)
    assert code == "S141" and text == "`Queue` says which calls are refused; leave this clause out"


@pytest.mark.parametrize("old, new, message", [
    ("        self.jobs.append(job)\n        return len(self.jobs)", "        self.jobs.append(job)\n        if len(self.jobs) > 9:\n            raise RuntimeError\n"
     "        return len(self.jobs)", "`Queue` is a model, and a model raises before it changes anything; move the test up"),
    ("            raise LookupError\n        return self.jobs[0]", "            raise LookupError\n        try:\n            return self.jobs[0]\n"
     "        except IndexError:\n            return ''", "a method of a model has no `try`; test the condition with `if`"),
])
def test_a_class_that_is_no_model(old: str, new: str, message: str) -> None:
    assert problems(changed(QUEUE, old, new) + RING) == [("S141", message)]


# --- smaller programs ----------------------------------------------------------------------------------------------------

def program(model: str, body: str, words: str = "implements, mutating", before: str = "") -> str:
    head = f"# sibon: 2027\nfrom __future__ import annotations\n\nfrom dataclasses import dataclass\n\nfrom sibon import {words}\n\n\n{before}"
    return f"{head}class Plain:\n{model}\n\n@implements(Plain)\nclass Quick:\n{body}"


NOTES = '''\
    def __init__(self) -> None:
        self.notes: dict[str, int] = {}

    @mutating
    def move(self, text: str) -> None:
        if text not in self.notes:
            raise KeyError(text)
        at = self.notes.pop(text)
        self.notes[text] = at

    @mutating
    def write(self, text: str) -> None:
        self.notes[text] = len(text)
'''
PLAIN = '''
    def plain(self) -> Plain:
        plain = Plain()
        plain.notes = clone(self.notes)
        return plain
'''


def test_the_order_of_keys_belongs_to_the_behaviour() -> None:
    words = "clone, implements, mutating"
    assert not open_goals(program(NOTES, NOTES + PLAIN, words))
    lazy = changed(NOTES, "        at = self.notes.pop(text)\n        self.notes[text] = at\n", "")
    assert open_goals(program(NOTES, lazy + PLAIN, words)) == {"Quick.move": ["the object is as after `Plain.move`"]}


LATE = "@dataclass(eq=False)\nclass Late(Exception):\n    at: int\n    text: str = ''\n\n\n"
METER = '''\
    def __init__(self) -> None:
        self.last = 0

    def _check(self, at: int) -> None:
        if at < self.last:
            raise Late(at, text="old")

    @mutating
    def step(self, at: int) -> None:
        self._check(at)
        if at > 100:
            raise Late(100)
        self.last = at
'''
METERS = '''
    def plain(self) -> Plain:
        plain = Plain()
        plain.last = self.last
        return plain
'''


@pytest.mark.parametrize("raised", ["KeyError", "IndexError"])
def test_a_subclass_of_the_exception_is_another_one(raised: str) -> None:
    refusing = "    def __init__(self) -> None:\n        self.last = 0\n\n    def get(self, at: int) -> int:\n        if at > 9:\n            raise LookupError\n        return at\n"
    assert not open_goals(program(refusing, refusing + METERS))
    text = program(refusing, changed(refusing, "LookupError", raised) + METERS)
    assert open_goals(text) == {"Quick.get": [f"{raised} is never raised by `Plain.get`"]}
    [report] = [r for n, r in reports(text).items() if n == "Quick.get"]
    assert report.verdict == "refuted"


@pytest.mark.parametrize("params, fits", [
    ("first: int, last: int = 3", True), ("first: int, last: int = 3, seen: int = 0", False), ("first: int", True), ("first: int, last: int = 4", False),
    ("first: int, last: int", False), ("last: int, first: int", False), ("first: int, *, last: int = 3", False), ("first: str, last: int = 3", False),
])
def test_the_constructor_of_a_data_class(params: str, fits: bool) -> None:
    text = program("    first: int\n    last: int = 3\n    log: list[int] = field(default_factory=list)\n\n    def end(self) -> int:\n        return self.last\n",
                   f"    def __init__(self, {params}) -> None:\n        self.first = first\n        self.last = {'last' if 'last' in params else 3}\n\n"
                   "    def _plain(self) -> Plain:\n        return Plain(self.first, self.last)\n\n    def end(self) -> int:\n        return self.last\n")
    text = text.replace("import dataclass\n", "import dataclass, field\n").replace("class Plain:", "@dataclass\nclass Plain:")
    if fits:
        assert not open_goals(text)
    else:
        assert any(code == "S141" and "`Quick(...)` and `Plain(...)` need the same parameters" in message for code, message in problems(text))


def test_the_fields_of_an_exception_belong_to_the_behaviour() -> None:
    assert not open_goals(program(METER, METER + METERS, before=LATE))
    for old, new in ('Late(at, text="old")', "Late(at)"), ("Late(100)", "Late(at)"):
        found = open_goals(program(METER, changed(METER, old, new) + METERS, before=LATE))
        assert "`Late` has the fields that `Plain.step` gives it, and nothing changes" in found["Quick.step"]


def test_a_class_can_change_before_it_raises_if_the_model_sees_nothing() -> None:
    body = changed(METER, "        self.last = 0\n", "        self.last = 0\n        self.calls = 0\n")
    body = changed(body, "        self._check(at)\n", "        self.calls += 1\n        self._check(at)\n")
    assert not open_goals(program(METER, body + METERS, before=LATE))


FIND = '''\
    def __init__(self) -> None:
        self.prices: dict[str, int] = {}

    @mutating
    def put(self, name: str, price: int) -> None:
        self.prices[name] = price

    def _find(self, name: str) -> int:
        if name not in self.prices:
            raise KeyError(name)
        return self.prices[name]

    def cost(self, name: str, n: int) -> int:
        if self._find(name) * n > 1000:
            raise ValueError(n)
        return self._find(name) * n + 1
'''
QUICK = '''\
    def __init__(self) -> None:
        self.prices: dict[str, int] = {}
        self.last = ""

    def plain(self) -> Plain:
        plain = Plain()
        plain.prices = clone(self.prices)
        return plain

    @mutating
    def put(self, name: str, price: int) -> None:
        self.prices[name] = price

    @mutating
    def cost(self, name: str, n: int) -> int:
        if name not in self.prices:
            raise KeyError(name)
        self.last = name
        total = self.prices[name] * n
        if total > 1000:
            raise ValueError(n)
        return total + 1
'''


def test_a_query_of_the_model_can_change_what_the_model_does_not_see() -> None:
    """The model refuses in calls that are only a part of a statement."""
    text = program(FIND, QUICK, "clone, implements, mutating")
    assert open_goals(text) == {"Quick.cost": ["self.last is unchanged when ValueError is raised; if it should change, say how in `then=`"]}
    text = changed(text, "        self.last = name\n        total = self.prices[name] * n\n", "        total = self.prices[name] * n\n")
    assert not open_goals(changed(text, "        return total + 1\n", "        self.last = name\n        return total + 1\n"))
    wrong = changed(text, "        return total + 1\n", "        self.prices = {}\n        return total + 1\n")
    assert "`Quick.plain()` stays the same, as `Plain.cost` changes nothing" in open_goals(wrong)["Quick.cost"]


def test_a_model_can_change_something_and_leave_before_it_refuses() -> None:
    model = '''\
    def __init__(self, limit: int) -> None:
        self.limit = limit
        self.rows: dict[str, int] = {}
        self.sum = 0

    @mutating
    def _put(self, key: str, n: int) -> int:
        self.rows[key] = n
        return len(self.rows)

    @mutating
    def add(self, key: str, n: int) -> int:
        if key in self.rows:
            if n > 0:
                self.rows[key] += n
            else:
                self.sum -= n
            return len(self.rows)
        if len(self.rows) >= self.limit:
            raise ValueError(key)
        return self._put(key, n)
'''
    body = changed(model, "            if n > 0:\n                self.rows[key] += n\n            else:\n                self.sum -= n\n            return len(self.rows)\n",
                   "            self.rows[key] += max(n, 0)\n            self.sum += max(-n, 0)\n            return len(self.rows)\n")
    plain = "\n    def plain(self) -> Plain:\n        plain = Plain(self.limit)\n        plain.rows = clone(self.rows)\n        plain.sum = self.sum\n        return plain\n"
    assert not open_goals(program(model, body + plain, "clone, implements, mutating"))
    goes_on = changed(model, "                self.sum -= n\n            return len(self.rows)\n", "                self.sum -= n\n")
    assert problems(program(goes_on, body + plain, "clone, implements, mutating")) == [
        ("S141", "`Plain` is a model, and a model raises before it changes anything; move the test up")]


def test_only_runs_follow_a_while_loop_of_a_model() -> None:
    model = '''\
    def __init__(self) -> None:
        self.lines: list[str] = []

    @mutating
    def add(self, new: list[str]) -> None:
        n = 0
        while n < len(new):
            self.lines.append(new[n])
            n += 1
'''
    body = '''\
    def __init__(self) -> None:
        self.lines: list[str] = []

    def plain(self) -> Plain:
        plain = Plain()
        plain.lines = self.lines[:]
        return plain

    @mutating
    def add(self, new: list[str]) -> None:
        self.lines.extend(new)
'''
    [(name, [goal])] = open_goals(program(model, body)).items()
    assert name == "Quick.add" and "it has a `while` loop" in goal
    outcomes = run_contracts(SourceFile("program.py", program(model, changed(body, "extend(new)", "extend(new[::-1])"))))
    assert outcomes["Quick.add"].failures


def test_words_of_sibon_can_be_names_of_the_program() -> None:
    model = NOTES.replace("text", "old").replace("at =", "same =").replace("= at", "= same")
    assert not open_goals(program(model, model + PLAIN, "clone, implements, mutating"))


@pytest.mark.parametrize("given, message", [
    ("to: Mut[list[int]]", "`to` is changed by the call, and `@implements` does not cover that yet; return the new value instead"),
    ("clock: Clock", "`clock` can give other answers on every call, and `@implements` does not cover that yet; take the answer instead"),
])
def test_parameters_that_are_not_covered(given: str, message: str) -> None:
    body = f"    def __init__(self) -> None:\n        self.n = 0\n\n    def ask(self, {given}) -> int:\n        return self.n\n"
    clock = "class Clock(Capability, Protocol):\n    def now(self) -> int: ...\n\n\n"
    text = program(body, body + "\n    def plain(self) -> Plain:\n        return Plain()\n", "Capability, Mut, implements", clock)
    assert problems(text.replace("import dataclass\n", "import dataclass\nfrom typing import Protocol\n")) == [("S141", message)] * 2


def test_a_model_in_another_file(tmp_path: Path) -> None:
    (tmp_path / "queues.py").write_text(QUEUE)
    head = "# sibon: 2027\nfrom queues import Queue\nfrom sibon import implements, invariant, mutating\n\n\n"
    wrong = changed(RING, "            raise IndexError\n", "            raise RuntimeError\n")
    for text, verdict in (RING, "proved"), (wrong, "refuted"):
        (tmp_path / "ring.py").write_text(head + text)
        src = SourceFile(str(tmp_path / "ring.py"), head + text)
        assert not check(src)
        found = {r.function: r for r in prove(src)}
        assert found["Ring.add"].verdict == verdict and not any(name.startswith("Queue") for name in found)
