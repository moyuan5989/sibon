"""Proved async programs under asyncio, with a host that answers in any order.

Proofs read `gather` as calls one after the other. Whatever the schedule is, the contracts have to hold.
"""
from __future__ import annotations

import ast
import asyncio
import copy
import importlib.util
import random
import sys
from collections.abc import Sequence
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

from adder.tool.replay.contract import Contract
from adder.tool.replay.instrument import functions
from adder.tool.replay.trusted import StandIns
from adder.tool.replay.values import Values, conforms, is_capability
from adder.tool.source import SourceFile
from adder.tool.surface.blocks import parse

PATH = Path(__file__).resolve().parents[2] / "conformance" / "proofs" / "coroutines.py"
SRC = SourceFile(str(PATH), PATH.read_text())
NODES = functions(parse(SRC))
CALLS = 60


@pytest.fixture(scope="module")
def program() -> ModuleType:
    spec = importlib.util.spec_from_file_location("coroutines_under_test", PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def host(capability: type, program: ModuleType, rng: random.Random) -> Any:
    """An implementation that waits for a while in every call, and then gives any answer that the contract allows."""
    answers = StandIns(Values())

    def method(name: str) -> Any:
        contract = Contract(SRC, f"{capability.__name__}.{name}", NODES[f"{capability.__name__}.{name}"], program.__dict__)

        def answer(self: Any, args: Sequence[Any], keywords: dict[str, Any]) -> Any:
            given = (self, *args, *(keywords.get(p, 1) for p in contract.params[1 + len(args):]))
            assert all(c.holds(given, *given, None) for c in contract.requires), contract.brief(given)
            found = answers.answer(contract, given, lambda: None)
            assert found is not None
            if isinstance(found.value, Exception):
                raise found.value
            return found.value

        async def later(self: Any, *args: Any, **keywords: Any) -> Any:
            for _ in range(rng.randrange(4)):
                await asyncio.sleep(0)
            return answer(self, args, keywords)

        def now(self: Any, *args: Any, **keywords: Any) -> Any:
            return answer(self, args, keywords)

        return later if isinstance(NODES[contract.name], ast.AsyncFunctionDef) else now

    names = [n.partition(".")[2] for n in NODES if n.startswith(f"{capability.__name__}.")]
    return type("Host", (), {n: method(n) for n in names} | {"__deepcopy__": lambda self, _: self})()


@pytest.mark.parametrize("name", [n for n, node in NODES.items() if isinstance(node, ast.AsyncFunctionDef) and not n.startswith("Http.")])
def test_contracts_hold_under_every_schedule(program: ModuleType, name: str) -> None:
    rng = random.Random(name)
    values = Values(texts=("h", "h1", "ha"))
    contract = Contract(SRC, name, NODES[name], program.__dict__)
    calls = 0
    with asyncio.Runner() as runner:
        for _ in range(CALLS * 20):
            now = [host(h, program, rng) if is_capability(h) else values.random(h, rng) for h in contract.hints]
            before = copy.deepcopy(now)
            if not all(map(conforms, now, contract.hints)) or not all(c.holds(before, *before, None) for c in contract.requires):
                continue
            calls += 1
            try:
                result = runner.run(contract.call(now))
            except Exception as error:
                declared = [r for r in contract.raises if isinstance(error, r.exception)
                            and (r.condition is None or r.condition.holds(before, *before, None))]
                assert declared, (contract.brief(before), error)
                assert all(r.then is None or r.then.holds(before, *now, error) for r in declared)
            else:
                assert conforms(result, contract.result)
                assert not [r for r in contract.raises if r.condition is not None and r.condition.holds(before, *before, None)]
                assert all(c.holds(before, *now, result) for c in contract.ensures), (contract.brief(before), result)
            if calls == CALLS:
                break
    assert calls >= CALLS // 2
