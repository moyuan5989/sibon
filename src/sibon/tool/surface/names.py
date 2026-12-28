"""Fixed name tables used by the syntax-level rules."""
from __future__ import annotations

import builtins
import sys

EDITION = "2027"

# Modules a Sibon module may import, besides other Sibon modules.
IMPORT_WHITELIST = frozenset({"sibon", "typing", "dataclasses", "enum", "collections.abc", "annotated_types"})

# What the sibon package exports. `None` means "not written yet".
SIBON_EXPORTS: dict[str, frozenset[str] | None] = {
    "sibon": frozenset({
        "SPEC", "Mut", "Own", "Capability", "requires", "ensures", "raises", "decreases", "diverges",
        "invariant", "assume", "prove", "reveal", "nonlinear", "compute", "bitvector", "old", "implies",
        "forall", "exists", "done", "calls", "trace", "clone", "mutating", "ghost", "lemma", "trusted", "opaque",
        "transparent",
    }),
    "sibon.aio": frozenset({"gather", "gather_all"}),
    "sibon.spec": None,
    "sibon.text": None,
    "sibon.caps": None,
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
    "sibon": SIBON_EXPORTS["sibon"] or frozenset(),
    "dataclasses": frozenset({"dataclass", "field", "replace"}),
    "typing": frozenset({"Annotated", "Literal", "NewType", "Protocol", "assert_never"}),
    "collections.abc": frozenset({"Callable", "Mapping", "Sequence"}),
    "annotated_types": frozenset({"Ge", "Gt", "Le", "Lt", "MinLen", "MaxLen"}),
}

ALLOWED_DECORATORS = frozenset({
    "dataclass", "property", "staticmethod", "classmethod", "mutating", "invariant", "ghost", "lemma", "opaque", "transparent", "trusted",
})

# The only consumers of a generator expression.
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

# The builtin exception classes user code may raise. OverflowError is not one of them: it reports that a result does
# not fit the machine, like MemoryError. Neither is ArithmeticError, which would catch it.
ERRORS: tuple[type[Exception], ...] = (
    ValueError, TypeError, LookupError, KeyError, IndexError, ZeroDivisionError, RuntimeError, NotImplementedError,
)
RAISABLE = frozenset(e.__name__ for e in ERRORS)
CATCHABLE = RAISABLE - {"RuntimeError"}         # RecursionError is one
_SUBCLASSES = {e.__name__: tuple(c.__name__ for c in ERRORS if e in c.__mro__) for e in ERRORS}


def exceptions(name: str) -> tuple[str, ...]:
    """Possible concrete classes of a declared exception, including the class itself."""
    return _SUBCLASSES.get(name, (name,))


# Options that keep the generated __init__, __eq__ and __hash__ structural.
RECORD_OPTIONS = frozenset({"frozen", "slots"})
EXCEPTION_OPTIONS = frozenset({"eq"})
FIELD_OPTIONS = frozenset({"default", "default_factory"})

INTERACTIVE = frozenset({"copyright", "credits", "license", "help", "exit", "quit"})
BUILTIN_NAMES = frozenset(n for n in dir(builtins) if not n.startswith("_") and n not in INTERACTIVE)
STDLIB = frozenset(sys.stdlib_module_names)


def is_builtin_exception(name: str) -> bool:
    obj = getattr(builtins, name, None)
    return isinstance(obj, type) and issubclass(obj, BaseException)
