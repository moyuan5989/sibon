"""Trusted functions and capabilities in a run: answers for the ones that do not run, and the coverage of the ones that do."""
from __future__ import annotations

import random
import sys
from collections.abc import Callable
from dataclasses import dataclass, is_dataclass
from types import CodeType
from typing import Any

from sibon.tool.replay.contract import Contract, Raises, shown
from sibon.tool.replay.values import Undecided, Values, conforms, field_hints
from sibon.tool.surface.blocks import FunctionNode, contract_block

SEED = 2027
TRIES = 100
RAISE = 0.3                                     # how often to raise an exception that can always be raised


@dataclass(frozen=True, slots=True)
class Answer:
    """What is returned, or the exception that is raised."""
    value: Any


class StandIns:
    """Answers for trusted functions and capabilities: anything that the contract allows.

    In one run, a trusted function gives the same answer for equal arguments. A capability does not have to.

    A failure that they lead to shows that the contract of the trusted function is too weak for the proof. What its body
    does can still be right.
    """

    def __init__(self, values: Values) -> None:
        self.values = values
        self.rng = random.Random(SEED)
        self.used = False
        self.given: dict[tuple[str, tuple[Any, ...], int], tuple[Contract, Answer]] = {}

    def begin(self) -> None:
        self.given = {}

    def answer(self, contract: Contract, args: tuple[Any, ...], step: Callable[[], None]) -> Answer | None:
        self.used = True
        key = contract.name, args, len(self.given) if contract.declared else 0
        if key not in self.given:
            found = self._find(contract, args, step)
            if found is None:
                return None
            self.given[key] = contract, found
        return self.given[key][1]

    def _find(self, contract: Contract, args: tuple[Any, ...], step: Callable[[], None]) -> Answer | None:
        if any(r.condition is not None and _open(r.condition.holds, args) for r in contract.raises):
            return None                                         # nobody can tell whether it has to raise
        must = [r for r in contract.raises if r.condition is not None and _holds(r.condition.holds, args, None)]
        can = [r for r in contract.raises if r.condition is None]
        for _ in range(TRIES):
            step()
            if must or can and self.rng.random() < RAISE:
                chosen = self.rng.choice(must + can)
                error = self._error(chosen)
                if chosen.then is None or _holds(chosen.then.holds, args, error):
                    return Answer(error)
            else:
                value = self.values.random(contract.result, self.rng)
                if conforms(value, contract.result) and all(_holds(c.holds, args, value) for c in contract.ensures):
                    return Answer(value)
        return None

    def _error(self, clause: Raises) -> Exception:
        cls = clause.exception
        if not is_dataclass(cls):
            return cls()
        return cls(*(self.values.random(h, self.rng) for h in field_hints(cls).values()))

    @property
    def of_functions(self) -> bool:
        """Whether a trusted function has answered in this run, and not only capabilities."""
        return any(not contract.declared for contract, _ in self.given.values())

    def described(self) -> str:
        """`parse('a') returns 1 and parse('') raises ValueError()`."""
        return " and ".join(f"{contract.brief(args)} {'raises' if isinstance(answer.value, Exception) else 'returns'} "
                            f"{shown(answer.value)}" for (_, args, _), (contract, answer) in self.given.items())


def _open(clause: Callable[..., Any], args: tuple[Any, ...]) -> bool:
    """Whether Python cannot decide the condition."""
    try:
        clause(args, *args, None)
    except Undecided:
        return True
    except Exception:
        pass
    return False


def _holds(clause: Callable[..., Any], args: tuple[Any, ...], value: Any) -> bool:
    try:
        return bool(clause(args, *args, value))
    except (Exception, Undecided):              # not defined for this value, or nobody can tell
        return False


class Lines:
    """The lines of a trusted function that have not run yet."""

    TOOL = sys.monitoring.COVERAGE_ID

    def __init__(self, contract: Contract, node: FunctionNode) -> None:
        block = contract_block(node)
        start = next((s.lineno for s in node.body if s is not block), node.lineno)
        own = [c for c in contract.body_codes if c.co_filename == contract.src.path]
        self.left = {line for code in own for *_, line in code.co_lines() if line is not None and line >= start}
        sys.monitoring.use_tool_id(self.TOOL, "sibon")
        sys.monitoring.register_callback(self.TOOL, sys.monitoring.events.LINE, self._reached)
        for code in own:
            sys.monitoring.set_local_events(self.TOOL, code, sys.monitoring.events.LINE)

    def _reached(self, _: CodeType, line: int) -> Any:
        self.left.discard(line)
        return sys.monitoring.DISABLE
