"""`@implements(Stock)`: the contracts which say that a class behaves like its model.

The model is an ordinary class. Its methods become functions of the object as it was before the call:

    def take(self, n: int) -> int:          def Stock%take%refused(self: Stock, n: int) -> str:
        if n > self.count:                      if n > self.count:
            raise ValueError(n)                     return "ValueError"
        self.count -= n                         return ""
        return self.count
                                            def Stock%take%outcome(self: Stock, n: int) -> tuple[int, Stock]:
                                                self% = clone(self)
                                                ...
                                                return self%.count, self%

Then the method of the model and the one of the class that implements it get the same contract: the first function says which exception
they raise, and the second one what they return and what becomes of the object. No program can use the names of these functions.
Errors that Python raises by itself become `raise` statements first, see `refuse`.
"""
from __future__ import annotations

import ast
import copy
import re
from collections.abc import Collection, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from typing import cast

from sibon.tool.surface.blocks import FunctionNode, bound_names, contract_block, has_docstring, is_spec_block
from sibon.tool.surface.names import CHANGING
from sibon.tool.surface.plain import field_types
from sibon.tool.surface.refuse import Refusals

type Problem = tuple[ast.AST, str]

IMPLEMENTS = "implements"
COMPLETE = "_sibon_complete"                             # an attribute of functions whose contracts name all exceptions
_ADDED = "_sibon_added"                                  # one of contract blocks that only have clauses of a model
_GENERATED = re.compile(r"(\w+)%(\w+)%[\w%]+")
_FUNCTIONS = ast.FunctionDef, ast.AsyncFunctionDef
MOST_SEARCHED = 12                                       # statements of a loop that becomes one condition
_MUTATORS = frozenset({"append", "extend", "insert", "remove", "pop", "clear", "sort", "reverse", "add", "discard", "update", "setdefault",
                       "popitem", "__delitem__", "__setitem__", "difference_update", "intersection_update", "symmetric_difference_update"})
_OLD, _SAME, _CLONE = "%old", "%same", "%clone"          # words of `sibon`, also where a program uses their names for something else


def complete(node: FunctionNode) -> str | None:
    """The method of a model that raises the same exceptions as this function."""
    found: str | None = getattr(node, COMPLETE, None)
    return found


def has_contract(node: FunctionNode) -> bool:
    """Whether somebody wrote a contract for a function."""
    block = contract_block(node)
    return block is not None and not hasattr(block, _ADDED)


def is_opaque(node: FunctionNode) -> bool:
    """Whether a function that a model turned into has a loop that proofs cannot follow. They know nothing about it, so it is not verified."""
    return shown(node.name) != node.name and any(isinstance(n, ast.While) for n in ast.walk(node))


def model_exceptions(node: FunctionNode) -> list[str]:
    """The exceptions of a method in the clauses that come from a model."""
    block, found = contract_block(node), list[str]()
    for stmt in block.body if block is not None else ():
        match stmt:
            case ast.Expr(ast.Call(ast.Name("raises"), [ast.Name(error), ast.Compare(ast.Call(ast.Name(asked))), *_])) if asked.endswith("%refused"):
                found.append(error)
            case _:
                pass
    return found


def shown(name: str) -> str:
    """The method that one of the functions is about."""
    return _GENERATED.sub(r"\1.\2", name)


def model_of(node: ast.ClassDef) -> ast.expr | None:
    """What `@implements(...)` names."""
    return next(iter(_named(node)), None)


def _named(node: ast.ClassDef) -> list[ast.expr]:
    return [d.args[0] for d in node.decorator_list
            if isinstance(d, ast.Call) and isinstance(d.func, ast.Name) and d.func.id == IMPLEMENTS and len(d.args) == 1 and not d.keywords]


def _marks(node: FunctionNode) -> set[str]:
    return {d.id for d in node.decorator_list if isinstance(d, ast.Name)}


def _is_none(node: FunctionNode) -> bool:
    return isinstance(node.returns, ast.Constant) and node.returns.value is None


@dataclass
class _Class:
    node: ast.ClassDef
    changing: Mapping[str, str]                              # the names of `insort`, `heappush` and the like
    methods: dict[str, FunctionNode] = field(init=False)

    def __post_init__(self) -> None:
        self.methods = {m.name: m for m in self.node.body if isinstance(m, _FUNCTIONS)}

    @property
    def name(self) -> str:
        return self.node.name

    @property
    def fields(self) -> list[ast.AnnAssign]:
        return [s for s in self.node.body if isinstance(s, ast.AnnAssign)]

    def operations(self, projection: str | None = None) -> dict[str, FunctionNode]:
        """The methods that everybody can call, without the constructor."""
        return {n: m for n, m in self.methods.items() if (not n.startswith("_") or n.startswith("__") and n not in ("__init__", "__repr__"))
                and n != projection and not _marks(m) & {"invariant", "ghost", "lemma", "staticmethod", "classmethod"}}

    def changes(self, method: str) -> bool:
        return "mutating" in _marks(self.methods[method])

    def after(self, stmts: Sequence[ast.stmt], itself: str, changed: bool) -> bool | None:
        """Whether the object can have changed when the statements are done, or None if they always leave the method or the loop."""
        for stmt in stmts:
            match stmt:
                case ast.Return() | ast.Raise() | ast.Break() | ast.Continue():
                    return None
                case ast.If(test, body, orelse):
                    changed = changed or self.modifies(test, itself)
                    ends = [self.after(b, itself, changed) for b in (body, orelse)]
                case ast.Match(_, cases):
                    ends = [self.after(c.body, itself, changed) for c in cases]
                    if not any(isinstance(c.pattern, ast.MatchAs) and c.pattern.pattern is None and c.guard is None for c in cases):
                        ends.append(changed)
                case _:
                    ends = [changed or self.modifies(stmt, itself)]
            if all(e is None for e in ends):
                return None
            changed = any(ends)
        return changed

    def modifies(self, stmt: ast.AST, itself: str) -> bool:
        for node in ast.walk(stmt):
            if isinstance(node, (ast.Attribute, ast.Subscript)) and isinstance(node.ctx, (ast.Store, ast.Del)) and _root(node) == itself:
                return True
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and _root(node.func) == itself:
                method = node.func.attr
                direct = isinstance(node.func.value, ast.Name) and method in self.methods
                if self.changes(method) if direct else method in _MUTATORS:
                    return True
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in self.changing and any(_root(a) == itself for a in node.args[:1]):
                return True
        return False


def _receiver(node: FunctionNode) -> str:
    return (node.args.posonlyargs + node.args.args)[0].arg


def _parameters(node: FunctionNode) -> list[ast.arg]:
    """Without `self`."""
    return [*(node.args.posonlyargs + node.args.args)[1:], *node.args.kwonlyargs]


def _name(text: str, store: bool = False) -> ast.Name:
    return ast.Name(text, ast.Store() if store else ast.Load())


def _call(function: str, *args: ast.expr) -> ast.Call:
    return ast.Call(_name(function), list(args), [])


def _at[T: ast.AST](made: T, place: ast.AST) -> T:
    """New nodes get the position of `place`. Copies of other code keep theirs."""
    for node in ast.walk(made):
        if isinstance(node, (ast.expr, ast.stmt, ast.arg, ast.keyword)) and not hasattr(node, "lineno"):
            ast.copy_location(node, place)
    return made


class _Model:
    """The functions that a model turns into."""

    def __init__(self, cls: _Class, classes: Mapping[str, _Class]) -> None:
        self.cls = cls
        self.classes = classes
        self.problems: list[Problem] = []
        self.raised: dict[str, tuple[str, ...]] = {}        # the exceptions of each method, without the ones that its calls must exclude
        self.searched: dict[str, bool] = {}                 # whether a loop is left in what says when a method raises
        for name in cls.methods:
            self._exceptions(name, ())

    def refused(self, method: str) -> str:
        return f"{self.cls.name}%{method}%refused"

    def field(self, method: str, exception: str, name: str) -> str:
        return f"{self.cls.name}%{method}%{exception}%{name}"

    def outcome(self, method: str) -> str:
        return f"{self.cls.name}%{method}%outcome"

    # --- what can be raised -----------------------------------------------------------------------------------

    def _exceptions(self, method: str, active: tuple[str, ...]) -> tuple[str, ...]:
        if method in self.raised or method in active:
            return self.raised.get(method, ())
        found: dict[str, None] = {}
        node = self.cls.methods[method]
        for stmt in _statements(node.body):
            if isinstance(stmt, ast.Raise) and (name := _exception(stmt)) is not None:
                found.setdefault(name)
            for call in self._calls(stmt, _receiver(node)) if node.args.posonlyargs + node.args.args else ():
                found.update(dict.fromkeys(self._exceptions(_method(call), (*active, method))))
        self.raised[method] = tuple(found)
        return self.raised[method]

    def _calls(self, stmt: ast.stmt, itself: str) -> list[ast.Call]:
        """The calls of methods of the model that a statement makes each time it runs, in their order. The statements in it are not looked at."""
        return [c for part in _parts(stmt) for c in _evaluated(part)
                if isinstance(c.func, ast.Attribute) and isinstance(c.func.value, ast.Name) and c.func.value.id == itself and c.func.attr in self.cls.methods]

    def called(self, stmt: ast.stmt, itself: str) -> tuple[str, ast.Call] | None:
        """The method of the model that a statement calls, if the call is the statement, or all that it returns or assigns."""
        match stmt:
            case ast.Expr(ast.Call(ast.Attribute(ast.Name(name), method)) as call) | ast.Return(ast.Call(ast.Attribute(ast.Name(name), method)) as call) \
                    | ast.Assign([_], ast.Call(ast.Attribute(ast.Name(name), method)) as call) \
                    | ast.AnnAssign(value=ast.Call(ast.Attribute(ast.Name(name), method)) as call) if name == itself and method in self.cls.methods:
                return method, call
            case _:
                return None

    def fields(self, exception: str) -> dict[str, ast.AnnAssign]:
        """The fields of an exception that the program defines."""
        cls = self.classes.get(exception)
        if cls is None:
            return {}
        inherited = {n: f for b in cls.node.bases if isinstance(b, ast.Name) for n, f in self.fields(b.id).items()}
        return inherited | {cast(ast.Name, f.target).id: f for f in cls.fields}

    # --- which exception ends a call ---------------------------------------------------------------------------

    def refusals(self, method: str) -> list[ast.FunctionDef]:
        """The functions that say which exception a call raises, and what is in its fields."""
        return [self._refusal(method, None)] + [self._refusal(method, (e, f)) for e in self.raised[method] for f in self.fields(e)]

    def _refusal(self, method: str, wanted: tuple[str, str] | None) -> ast.FunctionDef:
        """The name of the exception that a call raises, or `""`. `wanted`: a field of one exception, or None if the call does not raise that one."""
        self.wanted = wanted
        node = copy.deepcopy(self.cls.methods[method])
        itself = _receiver(node)
        body = [s for s in node.body[int(has_docstring(node.body)):] if not is_spec_block(s)]
        if method == "__init__":
            body = [cast(ast.stmt, _Locals(itself).visit(s)) for s in body]
        made = self._refusals(body, itself, False, False)
        if self.cls.after(made, itself, False) is not None:
            made.append(ast.Return(self._nothing()))
        first = [] if method == "__init__" else [ast.arg(itself, _name(self.cls.name))]
        if wanted is None:
            return self._function(self.refused(method), node, first, made, _name("str"))
        given = copy.deepcopy(self.fields(wanted[0])[wanted[1]].annotation)
        return self._function(self.field(method, *wanted), node, first, made, ast.BinOp(given, ast.BitOr(), ast.Constant(None)))

    def _nothing(self) -> ast.expr:
        return ast.Constant("" if self.wanted is None else None)

    def _raised(self, stmt: ast.Raise) -> ast.expr:
        """What the function returns where the model raises."""
        exception = _exception(stmt) or ""
        if self.wanted is None:
            return ast.Constant(exception)
        if exception != self.wanted[0]:
            return ast.Constant(None)
        fields = self.fields(exception)
        call = stmt.exc if isinstance(stmt.exc, ast.Call) else ast.Call(_name(exception), [], [])
        given = dict(zip(fields, call.args, strict=False)) | {k.arg: k.value for k in call.keywords if k.arg is not None}
        return given.get(self.wanted[1]) or copy.deepcopy(fields[self.wanted[1]].value) or ast.Constant(None)

    def _refuses(self, stmt: ast.stmt, itself: str, changed: bool) -> bool:
        """Whether an exception can leave the statement. After a change none may: the calls have to be such that they raise nothing."""
        return any(isinstance(s, ast.Raise) or not changed and any(self.raised.get(_method(c)) for c in self._calls(s, itself)) for s in _statements([stmt]))

    def _refusals(self, stmts: Sequence[ast.stmt], itself: str, changed: bool, more: bool) -> list[ast.stmt]:
        """The statements up to the last one that can raise. `more`: an exception can also come later.

        Where the object changes, no exception can come any more, so the function ends there.
        """
        states = [changed]
        for stmt in stmts:
            states.append(bool(self.cls.after([stmt], itself, states[-1])))
        made: list[ast.stmt] = []
        for i, stmt in enumerate(stmts):
            later = more or any(self._refuses(s, itself, states[j]) for j, s in enumerate(stmts) if j > i)
            if states[i]:
                self._refusing(stmt, itself, True, later)       # only for the problems in it
                if self.cls.after(made, itself, False) is not None:
                    made.append(_at(ast.Return(self._nothing()), stmt))
                continue
            if not later and not self._refuses(stmt, itself, False):
                break
            made += self._refusing(stmt, itself, False, later)
        return made

    def _refusing(self, stmt: ast.stmt, itself: str, changed: bool, later: bool) -> list[ast.stmt]:
        match stmt:
            case ast.Raise():
                if changed:
                    self.problems.append((stmt, f"`{self.cls.name}` is a model, and a model raises before it changes anything; move the test up"))
                return [_at(ast.Return(self._raised(stmt)), stmt)]
            case _:
                pass
        made: list[ast.stmt] = []
        for call in self._calls(stmt, itself) if not changed else ():
            if self.raised.get(_method(call)):
                why = f"{itself}%{_method(call)}"
                asked = _call(self.refused(_method(call)), _name(itself), *copy.deepcopy(call.args))
                asked.keywords = copy.deepcopy(call.keywords)
                found = ast.Compare(_name(why), [ast.NotEq()], [ast.Constant("")])
                if self.wanted is None and len(only := self.raised[_method(call)]) == 1:
                    found.left = asked                          # so that a loop around it is a search
                    made.append(_at(ast.If(found, [ast.Return(ast.Constant(only[0]))], []), stmt))
                    continue
                end = _name(why) if self.wanted is None else self._nothing()
                if self.wanted is not None and self.wanted[0] in self.raised[_method(call)]:
                    end = copy.deepcopy(asked)
                    end.func = _name(self.field(_method(call), *self.wanted))
                made += [_at(ast.Assign([_name(why, True)], asked), stmt), _at(ast.If(found, [ast.Return(end)], []), stmt)]
        inside = any(self._refuses(s, itself, changed) for s in _statements([stmt])[1:])
        if any(self.cls.modifies(p, itself) for p in _parts(stmt)):
            for nested in _statements([stmt])[1:]:
                self._refusing(nested, itself, True, True)
            return [*made, _at(ast.Return(self._nothing()), stmt)] if later or inside else made
        match stmt:
            case ast.If() if later or inside:
                stmt.body = self._refusals(stmt.body, itself, changed, later) or [ast.copy_location(ast.Pass(), stmt)]
                stmt.orelse = self._refusals(stmt.orelse, itself, changed, later)
                return [*made, stmt]
            case ast.Match() if later or inside:
                for case in stmt.cases:
                    case.body = self._refusals(case.body, itself, changed, later) or [ast.copy_location(ast.Pass(), stmt)]
                return [*made, stmt]
            case ast.For() | ast.While() if later or inside:
                stmt.body = self._refusals(stmt.body, itself, changed or self.cls.modifies(stmt, itself), True)
                return [*made, _search(stmt) or stmt]
            case _:
                pass
        if not later:
            return made
        if isinstance(stmt, ast.Return):
            return [*made, _at(ast.Return(self._nothing()), stmt)]
        return [*made, stmt]

    # --- what a call returns and changes ------------------------------------------------------------------------

    def effect(self, method: str) -> ast.FunctionDef:
        """The function that gives the result of a call that changes the object, and the changed object."""
        node = copy.deepcopy(self.cls.methods[method])
        itself = _receiver(node)
        body = [s for s in node.body[int(has_docstring(node.body)):] if s is not contract_block(node)]
        change = _Changed(self, itself, _is_none(node))
        made: list[ast.stmt] = [ast.Assign([_name(change.new, True)], _call(_CLONE, _name(itself)))]
        made += change.block(body)
        if _is_none(node):
            made.append(ast.Return(_name(change.new)))
        result: ast.expr = _name(self.cls.name)
        if not _is_none(node) and node.returns is not None:
            result = ast.Subscript(_name("tuple"), ast.Tuple([node.returns, result], ast.Load()), ast.Load())
        found = self._function(self.outcome(method), node, [ast.arg(itself, _name(self.cls.name))], made, result)
        given = [_name(itself), *(_name(p.arg) for p in _parameters(node))]
        self.promise(found, method, self.raises(method, given, None))
        return found

    def _function(self, name: str, node: FunctionNode, first: list[ast.arg], body: list[ast.stmt], result: ast.expr) -> ast.FunctionDef:
        args = node.args
        plain = [*first, *(args.posonlyargs + args.args)[1:], *args.kwonlyargs]
        for arg in plain:
            arg.annotation = copy.deepcopy(arg.annotation)
        made = ast.FunctionDef(name, ast.arguments([], plain, None, [], [], None, []), body, [], result, None, [])
        return _at(made, node)

    def loops(self, method: str, active: tuple[str, ...] = ()) -> bool:
        """Whether a method, or one that it calls, has a `while` loop. A proof does not know what the function of such a method returns."""
        node = self.cls.methods.get(method)
        if node is None:                                        # the constructor of a data class
            return False
        called = {n.func.attr for n in ast.walk(node) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and _root(n.func) == _receiver(node)}
        return any(isinstance(n, ast.While) for n in ast.walk(node)) or any(
            self.loops(m, (*active, method)) for m in called & self.cls.methods.keys() if m not in active and m != method)

    def searches(self, method: str) -> bool:
        """Whether a proof does not know when a method raises, because it is a `while` loop that finds out."""
        if method not in self.searched:
            self.searched[method] = True                        # a method that calls itself
            made = self.refusals(method) if self.raised.get(method) else []
            called = {m for m in self.cls.methods for f in made for n in ast.walk(f) if isinstance(n, ast.Name) and n.id == self.refused(m)}
            queries = {n.func.attr for f in made for n in ast.walk(f) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                       and n.func.attr in self.cls.methods and _root(n.func) == _receiver(self.cls.methods[method])}
            self.searched[method] = any(isinstance(n, ast.While) for f in made for n in ast.walk(f)) or any(map(self.searches, called)) \
                or any(map(self.loops, queries))
        return self.searched[method]

    # --- contracts ---------------------------------------------------------------------------------------------

    def raises(self, method: str, given: Sequence[ast.expr], now: ast.expr | None) -> list[ast.expr]:
        """The clauses that say when a method raises what. `now`: the object as the model sees it, if there is one before the call."""
        found: list[ast.expr] = []
        before = given if now is None else [_call(_OLD, now), *given[1:]]
        for exception in self.raised[method]:
            test = ast.Compare(_call(self.refused(method), *copy.deepcopy(given)), [ast.Eq()], [ast.Constant(exception)])
            of = self.of(method) if self.searches(method) else self.name(method)
            setattr(test, "said", f"{of} raises it")
            clause = _call("raises", _name(exception), test)
            then = [_same(ast.Attribute(_name("%error"), n, ast.Load()), _call(self.field(method, exception, n), *copy.deepcopy(before)),
                          f"`{exception}.{n}` is that of {of}") for n in self.fields(exception)]
            if then and now is not None:
                then.insert(0, _same(copy.deepcopy(now), _call(_OLD, copy.deepcopy(now)), f"a call that raises `{exception}` changes nothing"))
            if then:
                every = ast.BoolOp(ast.And(), [*then]) if len(then) > 1 else then[0]
                setattr(every, "said", f"`{exception}` has the fields that {of} gives it{', and nothing changes' if now is not None else ''}")
                clause.keywords = [ast.keyword("then", _lambda(every, "%error"))]
            found.append(clause)
        return found

    def name(self, method: str) -> str:
        return f"`{self.cls.name}{'(...)' if method == '__init__' else f'.{method}'}`"

    def of(self, method: str) -> str:
        advice = " (it has a `while` loop, which only `sibon test` can follow; a proof needs a `for` loop or a comprehension)"
        return f"{self.name(method)}{advice if self.loops(method) else ''}"

    def agreement(self, method: str, now: ast.expr, given: Sequence[ast.expr], silent: bool) -> list[ast.expr]:
        """The clauses about the result and the object of a method that changes the object. `now`: the object, as the model sees it."""
        whole = _call(self.outcome(method), _call(_OLD, copy.deepcopy(now)), *copy.deepcopy(given))
        of = self.of(method)
        if silent:
            return [_call("ensures", _same(copy.deepcopy(now), whole, f"the object is as after {of}"))]
        result, state = (ast.Subscript(copy.deepcopy(whole), ast.Constant(i), ast.Load()) for i in range(2))
        return [_call("ensures", _lambda(_same(_name("%result"), result, f"the result is that of {of}"))),
                _call("ensures", _same(copy.deepcopy(now), state, f"the object is as after {of}"))]

    def promise(self, node: FunctionNode, method: str, clauses: Sequence[ast.expr]) -> None:
        """Add clauses to the contract of a function. It names all exceptions then, also if a `raise` lets out others."""
        setattr(node, COMPLETE, self.name(method))
        block = contract_block(node)
        stmts = [_at(ast.Expr(c), node.returns or node) for c in clauses]
        if block is not None:
            block.body += stmts
        elif stmts:
            added = _at(ast.If(_name("SPEC"), cast(list[ast.stmt], stmts), []), node.returns or node)
            setattr(added, _ADDED, True)
            node.body.insert(int(has_docstring(node.body)), added)


def _lambda(body: ast.expr, given: str = "%result") -> ast.Lambda:
    return ast.Lambda(ast.arguments([], [ast.arg(given)], None, [], [], None, []), body)


def _same(one: ast.expr, other: ast.expr, said: str) -> ast.Call:
    """The claim that two values are the same. `said`: what a goal shows instead of its text."""
    claim = _call(_SAME, one, other)
    setattr(claim, "said", said)
    return claim


def _exception(stmt: ast.Raise) -> str | None:
    match stmt.exc:
        case ast.Name(name) | ast.Call(ast.Name(name)):
            return name
        case _:
            return None


def _method(call: ast.Call) -> str:
    assert isinstance(call.func, ast.Attribute)
    return call.func.attr


def _statements(block: Sequence[ast.stmt]) -> list[ast.stmt]:
    """The statements of a block, with everything that is nested in them."""
    return [n for s in block for n in ast.walk(s) if isinstance(n, ast.stmt)]


def _parts(stmt: ast.stmt) -> list[ast.expr]:
    """What a statement evaluates once each time it runs, before the statements in it."""
    match stmt:
        case ast.While():
            return []
        case ast.For():
            return [stmt.iter]
        case ast.If():
            return [stmt.test]
        case ast.Match():
            return [stmt.subject]
        case _:
            return [e for e in ast.iter_child_nodes(stmt) if isinstance(e, ast.expr)]


def _evaluated(expr: ast.AST) -> Iterator[ast.Call]:
    """The calls that an expression makes whatever its values are, each one after those in its arguments."""
    match expr:
        case ast.Lambda() | ast.JoinedStr():
            return
        case ast.BoolOp(values=[first, *_]) | ast.IfExp(test=first) | ast.Compare(left=first, ops=[_, _, *_]):
            yield from _evaluated(first)
        case ast.ListComp(generators=[first, *_]) | ast.SetComp(generators=[first, *_]) | ast.DictComp(generators=[first, *_]) \
                | ast.GeneratorExp(generators=[first, *_]):
            yield from _evaluated(first.iter)
        case _:
            for part in ast.iter_child_nodes(expr):
                yield from _evaluated(part)
            if isinstance(expr, ast.Call):
                yield expr


def _search(loop: ast.For | ast.While) -> ast.If | None:
    """`if any(C for x in xs): return E` for `for x in xs: if C: return E`, which a proof can follow."""
    ends = [s for s in _statements(loop.body) if isinstance(s, ast.Return)]
    given = {n.id for n in ast.walk(loop) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    if not isinstance(loop, ast.For) or not ends or len({ast.dump(s) for s in ends}) != 1 or given & {n.id for n in ast.walk(ends[0]) if isinstance(n, ast.Name)}:
        return None
    found = _found(loop)
    return None if found is None else _at(ast.If(found, [ends[0]], []), loop)


def _found(loop: ast.For) -> ast.expr | None:
    """Whether a loop comes to a `return`, if it does nothing else than to look for it."""
    def ends(stmts: Sequence[ast.stmt]) -> ast.expr | None:
        """Whether these statements do, or None if that cannot be said as one condition."""
        match stmts:
            case []:
                return ast.Constant(False)
            case [ast.Return(), *_]:
                return ast.Constant(True)
            case [ast.Continue(), *_]:
                return ast.Constant(False)
            case [stmt, *rest] if isinstance(stmt, ast.Pass) or is_spec_block(stmt):
                return ends(rest)
            case [ast.For() as inner, *rest]:
                one, other = _found(inner), ends(rest)
                return None if one is None or other is None else _either(one, other)
            case [ast.If(test, body, orelse), *rest]:
                one, other = ends([*body, *copy.deepcopy(rest)]), ends([*orelse, *rest])
                if one is None or other is None:
                    return None
                match one, other:
                    case ast.Constant(True), _:
                        return _either(test, other)
                    case ast.Constant(False), ast.Constant(False):
                        return other
                    case ast.Constant(False), _:
                        return ast.BoolOp(ast.And(), [ast.UnaryOp(ast.Not(), test), other])
                    case _, ast.Constant(False):
                        return ast.BoolOp(ast.And(), [test, one])
                    case _:
                        return ast.IfExp(test, one, other)
            case _:
                return None

    found = None if loop.orelse or len(_statements(loop.body)) > MOST_SEARCHED else ends(loop.body)
    return None if found is None else _call("any", ast.GeneratorExp(found, [ast.comprehension(loop.target, loop.iter, [], 0)]))


def _either(one: ast.expr, other: ast.expr) -> ast.expr:
    return one if isinstance(other, ast.Constant) and other.value is False else ast.BoolOp(ast.Or(), [one, other])


def _root(expr: ast.expr) -> str:
    while isinstance(expr, (ast.Attribute, ast.Subscript)):
        expr = expr.value
    return expr.id if isinstance(expr, ast.Name) else ""


class _Locals(ast.NodeTransformer):
    """The fields that `__init__` assigns, as local variables."""

    def __init__(self, itself: str) -> None:
        self.itself = itself

    def visit_Attribute(self, node: ast.Attribute) -> ast.expr:
        if isinstance(node.value, ast.Name) and node.value.id == self.itself:
            return ast.copy_location(ast.Name(f"{self.itself}%{node.attr}", node.ctx), node)
        return cast(ast.expr, self.generic_visit(node))

    def visit_AnnAssign(self, node: ast.AnnAssign) -> ast.stmt:
        made = cast(ast.AnnAssign, self.generic_visit(node))
        made.simple = int(isinstance(made.target, ast.Name))
        return made


class _Changed(ast.NodeTransformer):
    """The body of a method, working on a copy of the object that it returns."""

    def __init__(self, model: _Model, itself: str, silent: bool) -> None:
        self.model = model
        self.itself = itself
        self.new = f"{itself}%"
        self.silent = silent

    def block(self, stmts: Sequence[ast.stmt]) -> list[ast.stmt]:
        found: list[ast.stmt] = []
        for stmt in stmts:
            made = self.visit(stmt)
            found += made if isinstance(made, list) else [made]
        return found

    def visit_Name(self, node: ast.Name) -> ast.expr:
        return ast.copy_location(ast.Name(self.new, node.ctx), node) if node.id == self.itself else node

    def visit_Call(self, node: ast.Call) -> ast.expr:
        """`old(self.count)` is about the object as it was."""
        return node if isinstance(node.func, ast.Name) and node.func.id == "old" else cast(ast.expr, self.generic_visit(node))

    def visit_Expr(self, node: ast.Expr) -> ast.stmt | list[ast.stmt]:
        return self._through(node, None) or cast(ast.stmt, self.generic_visit(node))

    def visit_Assign(self, node: ast.Assign) -> ast.stmt | list[ast.stmt]:
        return self._through(node, node) or cast(ast.stmt, self.generic_visit(node))

    def visit_AnnAssign(self, node: ast.AnnAssign) -> ast.stmt | list[ast.stmt]:
        return self._through(node, node) or cast(ast.stmt, self.generic_visit(node))

    def visit_Return(self, node: ast.Return) -> ast.stmt | list[ast.stmt]:
        through = self._through(node, node)
        if through is not None:
            return through
        self.generic_visit(node)
        return self._returned(node)

    def _returned(self, node: ast.Return) -> ast.Return:
        value: ast.expr = _name(self.new)
        if not self.silent and node.value is not None:
            value = ast.Tuple([node.value, value], ast.Load())
        return _at(ast.Return(value), node)

    def _through(self, stmt: ast.stmt, user: ast.Return | ast.Assign | ast.AnnAssign | None) -> list[ast.stmt] | None:
        """A call of a method that changes the object, as one of its function. `user`: what is done with the result."""
        called = self.model.called(stmt, self.itself)
        if called is None or not self.model.cls.changes(called[0]):
            return None
        method, call = called
        args = [cast(ast.expr, self.visit(a)) for a in call.args]
        after = _call(self.model.outcome(method), _name(self.new), *args)
        after.keywords = [cast(ast.keyword, self.visit(k)) for k in call.keywords]
        if _is_none(self.model.cls.methods[method]):
            made: list[ast.stmt] = [_at(ast.Assign([_name(self.new, True)], after), stmt)]
            if isinstance(user, ast.Return):
                made.append(self._returned(ast.copy_location(ast.Return(None), stmt)))
            return made
        kept = "_" if user is None else f"{self.itself}%{method}"
        made = [_at(ast.Assign([ast.Tuple([_name(kept, True), _name(self.new, True)], ast.Store())], after), stmt)]
        if user is not None:
            user.value = _at(_name(kept), stmt)
            if isinstance(user, ast.Return):
                made.append(self._returned(user))
            else:
                made.append(cast(ast.stmt, self.generic_visit(user)))
        return made


# --- the class that implements the model ------------------------------------------------------------------------------

def _signature(node: FunctionNode, without_self: bool = True) -> tuple[str, ...]:
    args = copy.deepcopy(node.args)
    if without_self:
        (args.posonlyargs or args.args)[0] = ast.arg("self")
    return ast.dump(args), ast.dump(node.returns) if node.returns is not None else ""


def _default(value: ast.expr | None) -> str:
    """The default of a field or a parameter. A new list for each object is none, as no parameter can have that."""
    return "" if value is None or isinstance(value, ast.Call) else ast.dump(value)


class _Agreement:
    def __init__(self, model: _Model, cls: _Class) -> None:
        self.model = model
        self.cls = cls
        self.projection = self._projection()

    def _projection(self) -> FunctionNode | None:
        """The method that gives the object as the model sees it."""
        found = [m for m in self.cls.methods.values() if isinstance(m.returns, ast.Name) and m.returns.id == self.model.cls.name and not _parameters(m)
                 and not _marks(m) & {"mutating", "staticmethod", "classmethod"}]
        return found[0] if len(found) == 1 else None

    def problems(self) -> Iterator[Problem]:
        model, cls = self.model.cls, self.cls
        if self.projection is None:
            yield cls.node, f"`{cls.name}` needs one method that says which `{model.name}` an object stands for: " \
                            f"`def model(self) -> {model.name}: return {model.name}(...)`"
            return
        if "__init__" not in cls.methods:
            yield cls.node, f"`{cls.name}` needs an `__init__`, so that its objects start like those of `{model.name}`"
        theirs, ours = model.operations(), cls.operations(self.projection.name)
        for name in (n for n in theirs if n not in ours):
            yield cls.node, f"`{model.name}` has a method `{name}`, and `{cls.name}` has not"
        for name in (n for n in ours if n not in theirs):
            yield ours[name], f"`{model.name}` has no method `{name}`; add it there, or call it `_{name}` if nobody else needs it"
        for name in (n for n in ours if n in theirs):
            if _signature(ours[name]) != _signature(theirs[name]) or type(ours[name]) is not type(theirs[name]) \
                    or ("property" in _marks(ours[name])) != ("property" in _marks(theirs[name])):
                yield ours[name], f"`{cls.name}.{name}` and `{model.name}.{name}` need the same parameters, defaults and result"
        yield from self._clauses(model, theirs, ("requires", "raises"), "a model says with `raise` which calls it refuses, without a clause")
        yield from self._clauses(cls, ours, ("requires", "raises"), f"`{model.name}` says which calls are refused; leave this clause out")

    def _clauses(self, cls: _Class, methods: Mapping[str, FunctionNode], words: Sequence[str], message: str) -> Iterator[Problem]:
        for node in (*methods.values(), *([cls.methods["__init__"]] if "__init__" in cls.methods else [])):
            block = contract_block(node)
            for stmt in block.body if block is not None else []:
                if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Name) and stmt.value.func.id in words:
                    yield stmt, message

    def constructor(self) -> Problem | None:
        """Whether the two constructors take the same."""
        ours = self.cls.methods["__init__"]
        theirs = self.model.cls.methods.get("__init__")
        message = f"`{self.cls.name}(...)` and `{self.model.cls.name}(...)` need the same parameters"
        if theirs is not None:
            return None if _signature(ours) == _signature(theirs) else (ours, message)
        # The first fields of the data class are the parameters, and the others have defaults.
        fields, args = self.model.cls.fields, ours.args
        given = _parameters(ours)
        defaults = [None] * (len(given) - len(args.defaults)) + args.defaults
        right = not args.posonlyargs and not args.kwonlyargs and len(given) <= len(fields) and all(f.value is not None for f in fields[len(given):]) \
            and all(cast(ast.Name, f.target).id == p.arg and p.annotation is not None and ast.dump(p.annotation) == ast.dump(f.annotation)
                    and _default(f.value) == _default(d) for f, p, d in zip(fields, given, defaults, strict=False))
        return None if right else (ours, f"{message}: the fields in their order, with the same defaults, and the last ones can be missing if they have defaults")

    def promise(self) -> None:
        assert self.projection is not None
        model, cls = self.model, self.cls
        for name, node in cls.operations(self.projection.name).items():
            now = ast.Call(ast.Attribute(_name(_receiver(node)), self.projection.name, ast.Load()), [], [])
            given: list[ast.expr] = [_name(p.arg) for p in _parameters(node)]
            clauses = model.raises(name, [now, *given], now if "mutating" in _marks(node) else None)
            if model.cls.changes(name):
                clauses += model.agreement(name, now, given, _is_none(node))
            else:
                asked = self._query(name, now, node)
                clauses.append(_call("ensures", _lambda(_same(_name("%result"), asked, f"the result is that of {model.of(name)}"))))
                if "mutating" in _marks(node):
                    said = f"`{cls.name}.{self.projection.name}()` stays the same, as `{model.cls.name}.{name}` changes nothing"
                    clauses.append(_call("ensures", _same(copy.deepcopy(now), _call(_OLD, copy.deepcopy(now)), said)))
            model.promise(node, name, clauses)
        start = cls.methods["__init__"]
        now = ast.Call(ast.Attribute(_name(_receiver(start)), self.projection.name, ast.Load()), [], [])
        given = [_name(p.arg) for p in _parameters(start)]
        made = ast.Call(_name(model.cls.name), [], [ast.keyword(p.arg, _call(_CLONE, _name(p.arg))) for p in _parameters(start)])
        refusals = model.raises("__init__", given, None) if "__init__" in model.cls.methods else []
        model.promise(start, "__init__", [*refusals, _call("ensures", _same(now, made, f"the object is as after {model.of('__init__')}"))])

    def _query(self, name: str, now: ast.expr, node: FunctionNode) -> ast.expr:
        """The call of a method that changes nothing, on the model."""
        now = copy.deepcopy(now)
        if "mutating" in _marks(node):
            now = _call(_OLD, now)
        method = ast.Attribute(now, name, ast.Load())
        if "property" in _marks(node):
            return method
        keywords = [ast.keyword(p.arg, _name(p.arg)) for p in node.args.kwonlyargs]
        return ast.Call(method, [_name(p.arg) for p in (node.args.posonlyargs + node.args.args)[1:]], keywords)


def _changing(tree: ast.Module) -> dict[str, str]:
    """The names of `insort`, `heappush` and the like."""
    return {a.asname or a.name: a.name for s in tree.body if isinstance(s, ast.ImportFrom) for a in s.names if a.name in CHANGING}


def derive(tree: ast.Module) -> list[Problem]:
    """Give the classes with `@implements` and their models the contracts that follow from it."""
    chosen = [(n, m) for n in tree.body if isinstance(n, ast.ClassDef) and (m := model_of(n)) is not None]
    if not chosen:
        return []
    changing = _changing(tree)
    classes = {n.name: _Class(n, changing) for n in tree.body if isinstance(n, ast.ClassDef)}
    problems: list[Problem] = []
    models: dict[str, _Model] = {}
    agreements: list[_Agreement] = []
    for node, named in chosen:
        if len(_named(node)) > 1:
            problems.append((node, f"`{node.name}` implements more than one model, and `@implements` does not cover that yet"))
        node.decorator_list = [d for d in node.decorator_list if not (isinstance(d, ast.Call) and isinstance(d.func, ast.Name) and d.func.id == IMPLEMENTS)]
        model = classes.get(named.id) if isinstance(named, ast.Name) else None
        found = list(_unfit(classes[node.name], model, named, {n for n, _ in chosen}, _capabilities(tree)))
        problems += found
        if found or model is None:
            continue
        if model.name not in models:
            for method in model.methods.values():
                _refuse(model, method, classes, None)
            models[model.name] = _Model(model, classes)
        agreement = _Agreement(models[model.name], classes[node.name])
        found = list(agreement.problems())
        if not found and (other := agreement.constructor()) is not None:
            found = [other]
        problems += found
        if not found:
            agreements.append(agreement)
            for name, method in classes[node.name].operations().items():
                _refuse(classes[node.name], method, classes, models[model.name].raised.get(name, ()))
    for model_ in models.values():
        for name in (n for n, raised in model_.raised.items() if raised and n in model_.cls.methods):
            model_.refusals(name)
        problems += model_.problems
    if problems:
        return problems
    for model_ in models.values():
        functions = _functions(model_)
        at = tree.body.index(model_.cls.node)
        tree.body[at + 1:at + 1] = functions
    for agreement in agreements:
        agreement.promise()
    _import_words(tree)
    return []


def _refuse(cls: _Class, method: FunctionNode, classes: Mapping[str, _Class], wanted: Collection[str] | None) -> None:
    """Make the errors explicit that Python raises by itself. `wanted`: only these."""
    if method.name == "__init__" or not method.args.posonlyargs + method.args.args or wanted == ():
        return
    itself = _receiver(method)
    fields = {name: {cast(ast.Name, f.target).id: f.annotation for f in c.fields} for name, c in classes.items()}
    known: dict[str, ast.expr | None] = {f"{itself}.{n}": t for n, t in {**fields[cls.name], **field_types(cls.node)}.items()}
    for param in _parameters(method):
        match param.annotation:
            case ast.Subscript(ast.Name("Own"), kind):
                known[param.arg] = kind
            case kind:
                known[param.arg] = kind
    assigned = bound_names(method.body)
    known = {n: t for n, t in known.items() if n not in assigned}
    method.body = Refusals(known, fields, cls.changing, wanted).block(method.body, False, lambda s, changed: cls.after([s], itself, changed) is not False)


def make_refusals_explicit(tree: ast.Module, name: str, method: str) -> None:
    """The errors that Python raises by itself in a method, as `raise` statements in front of what raises them."""
    changing = _changing(tree)
    classes = {n.name: _Class(n, changing) for n in tree.body if isinstance(n, ast.ClassDef)}
    _refuse(classes[name], classes[name].methods[method], classes, None)


def problems_of(tree: ast.Module) -> list[Problem]:
    """What has to be known before classes with a base become classes without one."""
    return [(n, f"`{n.name}` has a base class, and `@implements` does not cover that yet")
            for n in tree.body if isinstance(n, ast.ClassDef) and n.bases and model_of(n) is not None]


def _unfit(cls: _Class, model: _Class | None, named: ast.expr, others: set[ast.ClassDef], capabilities: set[str]) -> Iterator[Problem]:
    if model is None or model is cls:
        yield named, "`@implements(...)` takes the name of another class of the program"
        return
    for one in (cls, model):
        if one.node.bases or one.node.type_params:
            yield one.node, f"`{one.name}` has a base class or type parameters, and `@implements` does not cover that yet"
        for method in one.methods.values():
            if isinstance(method, ast.AsyncFunctionDef):
                yield method, "`@implements` does not cover async methods yet"
            for param in _parameters(method) if not method.name.startswith("_") or one is model or method.name == "__init__" else ():
                named_ = {n.id for n in ast.walk(param.annotation) if isinstance(n, ast.Name)} if param.annotation is not None else set[str]()
                if "Mut" in named_:
                    yield param, f"`{param.arg}` is changed by the call, and `@implements` does not cover that yet; return the new value instead"
                elif named_ & capabilities:
                    yield param, f"`{param.arg}` can give other answers on every call, and `@implements` does not cover that yet; take the answer instead"
    if model.node in others:
        yield model.node, f"`{model.name}` implements a model itself, and `@implements` does not cover that yet"
    for method in model.methods.values():
        for node in ast.walk(method):
            if isinstance(node, (ast.Try, ast.TryStar)):
                yield node, "a method of a model has no `try`; test the condition with `if`"


def _capabilities(tree: ast.Module) -> set[str]:
    return {n.name for n in tree.body if isinstance(n, ast.ClassDef) and any(isinstance(b, ast.Name) and b.id == "Capability" for b in n.bases)}


def _functions(model: _Model) -> list[ast.stmt]:
    """The functions of a model. Its own methods get contracts that name them, so what callers know about these is complete."""
    made: list[ast.stmt] = []
    contracts: list[tuple[FunctionNode, list[ast.expr]]] = []
    for name, node in model.cls.methods.items():
        if _marks(node) & {"invariant", "ghost", "lemma", "staticmethod", "classmethod"} or not node.args.posonlyargs + node.args.args:
            continue
        if model.raised[name]:
            made += model.refusals(name)
        if name != "__init__" and model.cls.changes(name):
            made.append(model.effect(name))
        itself = _name(_receiver(node))
        given: list[ast.expr] = [_name(p.arg) for p in _parameters(node)]
        clauses = model.raises(name, given if name == "__init__" else [itself, *given], itself if model.cls.changes(name) else None)
        if name != "__init__" and model.loops(name):
            if not model.searches(name):
                contracts.append((node, clauses))
            continue                                            # the rest is true, but nothing that a proof can show
        if name != "__init__" and model.cls.changes(name):
            clauses += model.agreement(name, itself, given, _is_none(node))
        contracts.append((node, clauses))
    for node, clauses in contracts:
        if clauses:
            model.promise(node, node.name, clauses)
    return made


def _import_words(tree: ast.Module) -> None:
    """The contracts use words that the modules need not import."""
    known = {a.asname or a.name for s in tree.body if isinstance(s, ast.ImportFrom) and s.module == "sibon" for a in s.names}
    words = [ast.alias(n) for n in ("SPEC", "ensures", "raises") if n not in known] + [ast.alias(n[1:], n) for n in (_OLD, _SAME, _CLONE)]
    line = ast.ImportFrom("sibon", words, 0)
    for node in (line, *words):
        ast.copy_location(node, tree.body[0])
    first = next(i for i, s in enumerate(tree.body)
                 if not (isinstance(s, ast.ImportFrom) and s.module == "__future__" or i == 0 and has_docstring(tree.body)))
    tree.body.insert(first, line)
