"""What the solver is asked about a function does not depend on the other functions of its module."""
from pathlib import Path

import pytest

from sibon.tool.source import SourceFile
from sibon.tool.surface.blocks import parse
from fuzz_proofs import functions_of, queries

CONFORMANCE = Path(__file__).parents[2] / "conformance"
MODULES = [*sorted((CONFORMANCE / "proofs").glob("*.py")), CONFORMANCE / "holes" / "v23_equation_of_another_function.py"]


@pytest.mark.parametrize("path", MODULES, ids=lambda p: p.stem)
def test_each_function_alone_has_the_same_queries(path: Path) -> None:
    src = SourceFile(path.name, path.read_text(encoding="utf-8"))
    together = queries(src)
    for name, _ in functions_of(parse(src)):
        assert queries(src, name)[name] == together[name], name
