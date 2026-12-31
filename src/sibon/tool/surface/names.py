"""Fixed name tables used by the syntax-level rules."""
from __future__ import annotations

import ast
import builtins
import sys

EDITION = "2027"

# Modules a Sibon module may import, besides other Sibon modules.
IMPORT_WHITELIST = frozenset({"sibon", "typing", "dataclasses", "enum", "bisect", "heapq", "collections", "collections.abc", "abc", "annotated_types"})

# What the sibon package exports. `None` means "not written yet".
SIBON_EXPORTS: dict[str, frozenset[str] | None] = {
    "sibon": frozenset({
        "SPEC", "Mut", "Own", "Capability", "requires", "ensures", "raises", "decreases", "diverges",
        "invariant", "assume", "prove", "reveal", "nonlinear", "compute", "bitvector", "old", "implies", "same", "is_heap",
        "forall", "exists", "done", "calls", "trace", "clone", "mutating", "implements", "ghost", "lemma", "trusted", "opaque",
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
INSTEAD = {"NamedTuple": "a class with `@dataclass(frozen=True)`", "TypedDict": "a class with `@dataclass`", "IntEnum": "`Enum`", "StrEnum": "`Enum`"}

# Contract and proof vocabulary.
CONTRACT_CLAUSES = frozenset({"requires", "ensures", "raises", "decreases", "diverges"})
LOOP_CLAUSES = frozenset({"invariant", "decreases"})
PROOF_STATEMENTS = frozenset({"assume", "prove", "reveal"})
ALL_CLAUSES = CONTRACT_CLAUSES | LOOP_CLAUSES | PROOF_STATEMENTS
SPEC_ONLY_FUNCTIONS = frozenset({"old", "done", "calls", "implies", "same", "is_heap", "forall", "exists"})
COMMON_WORDS = frozenset({"same", "is_heap"})                      # a program that does not import them can define them

# The functions that change a list, and the methods that the later stages know them as. No program can write those names.
CHANGING = {"insort": "%insort_right", "insort_right": "%insort_right", "insort_left": "%insort_left",
            "heapify": "%heapify", "heappop": "%heappop", "heappush": "%heappush"}

# Where the names that a module most often forgets to import come from.
VOCABULARY: dict[str, frozenset[str]] = {
    "sibon": SIBON_EXPORTS["sibon"] or frozenset(),
    "dataclasses": frozenset({"dataclass", "field", "replace"}),
    "typing": frozenset({"Annotated", "Literal", "NewType", "Optional", "Protocol", "Self", "Union", "assert_never", "override"}),
    "collections": frozenset({"defaultdict", "deque"}),
    "bisect": frozenset({"bisect_left", "bisect_right", "insort"}),
    "heapq": frozenset({"heapify", "heappop", "heappush"}),
    "collections.abc": frozenset({"Callable", "Mapping", "Sequence"}),
    "abc": frozenset({"ABC", "abstractmethod"}),
    "annotated_types": frozenset({"Ge", "Gt", "Le", "Lt", "MinLen", "MaxLen"}),
}

ALLOWED_DECORATORS = frozenset({
    "dataclass", "property", "staticmethod", "classmethod", "mutating", "invariant", "ghost", "lemma", "opaque", "transparent", "trusted",
    "abstractmethod", "override",
})

# Methods that a class can define for operators and builtin functions, by the number of their parameters after `self`.
SPECIAL_OPERATORS: dict[type[ast.AST], str] = {
    ast.Add: "__add__", ast.Sub: "__sub__", ast.Mult: "__mul__", ast.FloorDiv: "__floordiv__", ast.Mod: "__mod__",
    ast.Pow: "__pow__", ast.BitOr: "__or__", ast.BitAnd: "__and__", ast.BitXor: "__xor__", ast.LShift: "__lshift__",
    ast.RShift: "__rshift__", ast.Lt: "__lt__", ast.LtE: "__le__", ast.Gt: "__gt__", ast.GtE: "__ge__",
}
SPECIAL_METHODS = {**dict.fromkeys(SPECIAL_OPERATORS.values(), 1), "__contains__": 1, "__getitem__": 1,
                   **dict.fromkeys(("__len__", "__neg__", "__str__", "__repr__"), 0)}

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
