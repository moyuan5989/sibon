"""Fixed name tables used by the syntax-level rules."""
from __future__ import annotations

import builtins
import sys

EDITION = "2027"

# 4.1: modules an Adder module may import, besides other Adder modules.
IMPORT_WHITELIST = frozenset({"adder", "typing", "dataclasses", "enum", "collections.abc", "annotated_types"})

# Exported vocabulary of the adder package (design 5.9). `None` means "not written yet".
ADDER_EXPORTS: dict[str, frozenset[str] | None] = {
    "adder": frozenset({
        "SPEC", "Mut", "Own", "Capability", "requires", "ensures", "raises", "decreases", "diverges",
        "invariant", "assume", "prove", "reveal", "nonlinear", "compute", "bitvector", "old", "implies",
        "forall", "exists", "done", "calls", "trace", "clone", "mutating", "ghost", "lemma", "trusted", "opaque",
        "transparent",
    }),
    "adder.aio": frozenset({"gather", "gather_all"}),
    "adder.spec": None,
    "adder.text": None,
    "adder.caps": None,
}

BANNED_IMPORTS: dict[str, frozenset[str]] = {
    "typing": frozenset({
        "Any", "cast", "TypeIs", "TypeGuard", "TYPE_CHECKING", "NamedTuple", "TypedDict", "no_type_check",
        "overload", "get_type_hints", "runtime_checkable", "ClassVar",
    }),
    "enum": frozenset({"IntEnum", "StrEnum", "Flag", "IntFlag", "ReprEnum"}),
    "dataclasses": frozenset({"fields", "asdict", "astuple", "make_dataclass", "is_dataclass", "InitVar", "KW_ONLY"}),
}

# Contract and proof vocabulary.
CONTRACT_CLAUSES = frozenset({"requires", "ensures", "raises", "decreases", "diverges"})
LOOP_CLAUSES = frozenset({"invariant", "decreases"})
PROOF_STATEMENTS = frozenset({"assume", "prove", "reveal"})
ALL_CLAUSES = CONTRACT_CLAUSES | LOOP_CLAUSES | PROOF_STATEMENTS
SPEC_ONLY_FUNCTIONS = frozenset({"old", "done", "calls", "implies", "forall", "exists"})

# Where the names that a module most often forgets to import come from.
VOCABULARY: dict[str, frozenset[str]] = {
    "adder": ADDER_EXPORTS["adder"] or frozenset(),
    "dataclasses": frozenset({"dataclass", "field", "replace"}),
    "typing": frozenset({"Annotated", "Literal", "NewType", "Protocol", "assert_never"}),
    "collections.abc": frozenset({"Callable", "Mapping", "Sequence"}),
    "annotated_types": frozenset({"Ge", "Gt", "Le", "Lt", "MinLen", "MaxLen"}),
}

ALLOWED_DECORATORS = frozenset({
    "dataclass", "mutating", "invariant", "ghost", "lemma", "opaque", "transparent", "trusted",
})

# 4.4: the only consumers of a generator expression.
GENEXP_CONSUMERS = frozenset({
    "all", "any", "sum", "min", "max", "tuple", "list", "set", "frozenset", "sorted", "gather_all",
})
VIEW_FUNCTIONS = frozenset({"enumerate", "zip", "reversed"})
VIEW_METHODS = frozenset({"items", "keys", "values"})

DYNAMIC = frozenset({
    "eval", "exec", "compile", "getattr", "setattr", "delattr", "hasattr", "globals", "locals", "vars",
    "issubclass", "callable", "dir", "id", "hash", "__import__",
})
AMBIENT = frozenset({"print", "open", "input", "exit", "quit", "breakpoint", "help"})
LAZY_ITERATION = frozenset({"map", "filter", "iter", "next", "aiter", "anext"})
FORMATTING = frozenset({"repr", "format", "ascii"})
FLOAT_NAMES = frozenset({"float", "complex"})
EXCLUDED_TYPES = frozenset({"bytearray", "memoryview", "object", "NamedTuple", "TypedDict", "Decimal",
                            "IntEnum", "StrEnum", "Flag", "IntFlag", "Any"})

# 4.5: the builtin exception classes user code may raise and catch. OverflowError is not one of them: it
# reports that a result does not fit the machine, like MemoryError.
RAISABLE = frozenset({"ValueError", "KeyError", "IndexError", "ZeroDivisionError"})

# 4.8: options that keep the generated __init__, __eq__ and __hash__ structural.
RECORD_OPTIONS = frozenset({"frozen", "slots"})
EXCEPTION_OPTIONS = frozenset({"eq"})
FIELD_OPTIONS = frozenset({"default", "default_factory"})

INTERACTIVE = frozenset({"copyright", "credits", "license", "help", "exit", "quit"})
BUILTIN_NAMES = frozenset(n for n in dir(builtins) if not n.startswith("_") and n not in INTERACTIVE)
STDLIB = frozenset(sys.stdlib_module_names)


def is_builtin_exception(name: str) -> bool:
    obj = getattr(builtins, name, None)
    return isinstance(obj, type) and issubclass(obj, BaseException)
