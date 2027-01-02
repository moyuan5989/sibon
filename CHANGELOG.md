# Changelog

## Unreleased

- `@implements(Queue)` on a class proves that it behaves like `Queue`, a simpler class with the same public methods: the same exceptions, results and
  objects, one call at a time. The simple class is the whole specification, also where `self.scores[name]` raises a `KeyError` by itself. See "A class and its
  model" in the reference.
- `heappush`, `heappop` and `heapify` from `heapq`, and `is_heap(xs)` for specifications. The checker finds by itself that a field or a list in a loop stays
  a heap. With `@implements` it proves that a class with a heap behaves like one that sorts a list each time.
- `del xs[a:b]` and `xs[a:b] = ys` for lists. This was error C205.
- `(day,) < (day, name)`: a tuple can be compared with a longer one that begins with the same types, also in `bisect_left(rows, (day,))`.
- `out = []`, `seen = set()` and `best = None` need no annotation if the function shows the type, as with `out.append(1)`. Fields of a class need none
  for values such as `[0] * size`, `list(xs)` or `(name, 1)`.
- `d.keys()` as a set, such as `wanted - d.keys()`; `raise AssertionError(...)`, which means `assert False`; `reversed(text)`.
- A class can have methods with the names `keys`, `values` and `items`. Their calls were taken for views of a dictionary, which was error S414 or S115.
- `sibon test` and the search for counterexamples no longer call a function with a `grid` whose rows are the same list, which no caller can pass.
- What `xs[i], xs[j] = xs[j], xs[i]` raises for mutable elements can be caught: `try: ... except KeyError:`.
- A name for a part can change it: `rows = self.rooms[room]`, then `rows.append(x)`. Also `rows = d.setdefault(k, [])` and the variable of a
  loop, as in `for item in items: item.paid = True`. This was error S505.
- What a loop does to each element is known without an invariant, if the new value can be said in terms of the old one: after
  `for row in grid: row.append(1)`, `grid[i] == old(grid)[i] + [1]`. What a loop does not change in a container is known to stay.
- A private function can return a part of its argument: `def _shelf(self, n): return self.shelves.get(n, [])`. A call stands for the
  expression, so `books = self._shelf(n)` is a view. This was error S506.
- `sorted(names, key=self.weight)` also if `weight` can raise or has a precondition. That it does not fail here is proved, as it was for
  `key=lambda n: self.weight(n)`. This was error S417.
- A model can refuse in a loop: `for row in rows: if row.end > start: raise ...` is understood as `any(...)`, also with `continue`, loops in
  the loop, and calls of methods that refuse.
- `for` loops in models and in functions that a contract calls: `ensures(lambda r: r == slow(xs))` can be proved from the body of `slow`. A loop that adds
  up, filters, or sets a key for each element is the same as the `sum` or comprehension. Until now a proof knew nothing about such a function without a
  contract of its own.
- Two loops over the same elements are compared round by round: `ensures(lambda r: r == slow(xs))` is proved without an invariant if both functions do the
  same in each round, whatever their variables are called. This also proves methods with a loop against their model.
- What a helper returns is known where a contract or a model calls it inside of `any(...)` or a comprehension: `any(x > n for x in self._rows(day))`.
- A goal that exhausts the solver gets eight times the resources in the end, at most six goals in a file.
- Elements with equal keys keep their order: `sorted(sorted(d), key=lambda n: d[n], reverse=True)` is known to be the same as
  `[n for _, n in sorted([(-v, n) for n, v in d.items()])]`.
- A method that only looks something up, such as `return self.weights[name]`, is the same as the expression in comprehensions and keys.
- A public method without a contract can also be called while an invariant of `self` is broken, and an exception of a private one can be one that its
  caller declares, also through several calls.
- `d.get(k, [])` where the values of `d` can change: the result is a view of the dictionary, like `d[k]`. This was error S425.
- Stars in displays: `[*xs, x]`, `(name, *pair)`, `{*a, *b}`, `{**d, key: value}`. This was error D308.
- `row[1:]` for a tuple of fixed length: of a `tuple[str, int, int]` it is a `tuple[int, int]`. This was error S419.
- The variable of a `for` loop can be used again after an assignment: `for i in xs: ...`, then `i = ready.pop()`. This was error S126.
- A method that changes `self` without `@mutating` is reported once, as S509, and `sibon fix` adds the decorator. Every change was an error S505.
- A private method without a contract can be called while an invariant of `self` is broken, and can leave one broken. If it has no proof of its own, it is
  proved as a part of the methods that call it: `self._close(day)` after `del self.talks[name]`.
- `[n for _, n in sorted((-len(n), n) for n in names)]` is known to be `sorted(names, key=lambda n: (-len(n), n))`.
- `sorted(names, key=len)[0]` is known to be `min(names, key=len)`, also if several names are equally short.
- `sorted(d) == sorted(e)` if the keys of two dictionaries, or the elements of two sets, are the same.
- `time // width * width` as the name of a group: a goal that exhausts the solver is also tried without the meaning of products of two unknowns.
- `[n for n in xs if len(n) == 5]` is known to be the same for `xs` and for `[n for n in xs if len(n) > 3]`.
- What a loop changes only on its way out, before a `return`, `raise` or `break`, is known to be as it was while the loop goes on.
- `[v for v in d.values() if v > 3]` and `{k: v for k, v in d.items() if v > 3}` are known to keep the order of `d`.
- Two comprehensions that have to be equal are also compared round by round: the same source, then the same condition and item for any element.
- `"".join(letters)` for a list of single characters has their number and order, and `"".join(a + b) == "".join(a) + "".join(b)`. So a text can be kept as
  a list of characters.
- If a list chosen by a condition has one element, only one place of the source satisfies the condition. So a group with a count can be dropped when its
  count comes to zero.
- An `@invariant` can rely on the ones above it. One that divides by `self.width` needs no `self.width > 0 and ...` if another one says so before it.
- `raise ValueError(name, 3)`: builtin exceptions take any number of immutable arguments.
- What a comprehension chooses from a sorted list is known to be what it chooses from the list, sorted. Two lists of tuples with the same elements are known
  to be sorted to the same list, as before for numbers and texts.
- The checker knows what becomes of `[(-points, name) for name, points in scores.items()]`, also with an `if` and also sorted, when a key goes or gets another
  value. So it proves that a sorted list kept beside a dictionary still agrees with it.
- Comprehensions with conditions are compared element by element, without a lemma: `[x for x in xs if not x < 1]` with `[x for x in xs if x > 0]`,
  `sum(0 if x.paid else x.price for x in xs)` with `sum(x.price for x in xs if not x.paid)`, and what a condition chooses plus what it leaves out with the whole.
- In a sorted list `[x for x in xs if low <= x < high]` is `xs[bisect_left(xs, low):bisect_left(xs, high)]`, and `bisect_left(sorted(xs), low)` is how many
  elements of `xs` are less than `low`.
- `rows.insert(i, x)` leaves `sorted(rows + [x])` if `rows` is sorted and `x` fits between its two neighbours. So for a list of ranges that do not overlap
  it is enough to look at the ones before and after the place.
- `deque` from `collections`, with `popleft` and `appendleft`. For proofs it is a list.
- `out.append(xs.pop())`, `n - xs.pop()`: a statement can read variables before a call that changes something. This was error S416.
- `bisect_left`, `bisect_right`, `insort` and their other names from `bisect`, with two arguments. The checker proves that a list stays in order, that a
  search finds what is there, and that what stands before and after the place fits.
- `xs == sorted(xs)`, also with a `key`, is now "every two elements are in order" for the checker. Loops and methods that keep a list in order are proved faster,
  and without a second statement of the order with indexes.
- `same(a, b)` in specifications: equal, with the keys of all dictionaries in the same order.
- If a function calls a helper that raises an exception of the program and has no contract, the checker knows what is in the fields of the exception.
- `sibon check` and `sibon test` show errors that calls lead to before everything else, and only name the functions with other open goals until
  these errors are fixed. `sibon test` prints one line for all functions whose runs have nothing special.
- A counterexample for a private function no longer counts as such an error: its callers may exclude it, and their own runs show if they do not.
- Counterexamples are found for more classes with invariants that relate their fields. The search could spend all its time on small objects that break them.
- A function that only computes something from `self` is unfolded without a new proof of the invariants of `self`. Proofs with `@implements` need this for each method.
- `sibon check` takes much less time for large files. Queries for the solver are the same as before, but common parts are kept; the search for
  invariants of classes and of loops leaves out what cannot change its result.
- A function without parameters is run before anything is proved, and its run is its proof, also if a proof would have been possible.
- `sibon check --fn NAME` shows for every open goal which parts of a conjunction are open and what is known at that point, with the postconditions of
  calls in terms of the caller. It also names the proofs that use a goal that is open. With `--json` this is in `view` and `conditional`.
- A call whose result is not used, such as `gauss(n)` for `def gauss(n: int) -> None`, gives the caller the postconditions of the function. Until now
  they were ignored unless the function was a `@lemma`, so inductions written without it failed.
- `{k: ... for k, v in d.items() if ...}` has its keys in the order of `d`, and `{k: v for k, v in d.items()}` is `d`. So `list(...)` of such a dictionary, and
  a dictionary with one value changed in place, can be compared with a comprehension that builds the same.
- `[x for x in xs if x not in done]` is the same list for the checker as with `ys[:n]` in place of `done`, if the two are known to be equal. Proofs about code
  that filters by a slice are much faster.
- `x in (2, True)` for an `int`, and other searches among values that are equal only for Python, are error S411, and `set[int] | frozenset[int]` is S405.
  Proofs told `1` from `True`, so they could say that such a value was not found.
- Fixed a crash for a lambda or a comprehension with a variable that has the name of a class with an `__init__`.
- A loop that changes `self` can break an invariant, if it is restored before the method ends: `for i in range(len(self.items)): self.items[i] //= 2`, and then
  `self.total = sum(self.items)`. Until now every round had to keep all invariants. The checker finds out which ones the rounds keep.
- Proofs use that sorting is stable: `sorted(sorted(names), key=lambda n: weights[n])` has the same order as the rows `sorted([(weights[n], n) for n in names])`.
- What `weights[name] = w`, `del weights[name]` or `hidden.add(name)` does to a comprehension that looks up names, and to the same rows when they are sorted:
  only the row of `name` changes. So a class that keeps its rows sorted with `insort` and `pop` can be compared with one that sorts them each time.
- Fixed the key of `d.setdefault(self.size, []).append(x)`: if it was a property that the new row changes, proofs evaluated it a second time.

## 0.2.0a3 (2026-12-29)

- `sibon check` finds invariants of classes with an `__init__`, such as `all(t.room in self.rooms for t in self.talks.values())`, and proves that
  all methods keep them. So `self.rooms[self.talks[title].room]` needs no `@invariant` and no check. `--suggest` lists them.
- `[d[k] for k in d if ...]` and `[v for k, v in d.items() if ...]` are the same to the checker, also as the result of a loop, and
  `sum(d[k] for k in d)` is `sum(d.values())`.
- After a loop that only sets `d[k]` or `xs[i]`, or changes what they hold, the old keys are still there and the list has its length. That needs no invariant.
- Functions that call many others are checked much faster: 0.2.0a2 could take minutes for one.

## 0.2.0a2 (2026-12-29)

The first version on PyPI.

- Sibon runs on Python 3.12, 3.13 and 3.14 as well as 3.15. Before 3.14 an annotation that uses a later name needs
  `from __future__ import annotations`; `sibon check` reports it (`S408`) and `sibon fix` adds the import.
- `sibon check` proves the contracts; before, that needed `--level L3`. `--fast` leaves the proofs out. With `--json`, the last
  record says whether anything is left to prove.
- `sibon check` also proves what a file needs from the modules that it imports. It exits with 2 if none of the
  files is a Sibon module.
- `sibon check` finds measures and invariants of common loops, such as sums, searches, grouping by a key, collecting keys and filling a list, so many loops need
  no clauses.
- What a round of a `for` loop finds out about values that the loop does not change is known for all finished rounds. Searches need no
  invariant, also in nested loops, and a loop in `if SPEC:` proves something for every element.
- Type aliases can have parameters: `type Outcome[T] = Good[T] | Bad`.
- Specifications can quantify over all values of a type: `forall(int, lambda n: ...)` and `exists(...)`.
- `sibon check` and `sibon test` also start runs from earlier ones that returned, with one more element or one change. They find errors that need
  several steps, such as the fourth event of an order.
- `raises(E)` without `then=` also says that nothing has changed when `E` is raised. A function that leaves something behind says so:
  `raises(E, then=...)`.
- Callers know that the fields that a function never changes are the same, without a clause. `sibon contracts` prints them.
- `sibon check` and `sibon test` also run methods on objects that the constructor and other methods made, and show the calls that lead to an error:
  `rota = Rota(); rota.employee('a', set()); ...`. If there are none, they ask for an `@invariant`.
- A `raise` statement needs no `raises` clause any more. `sibon check` and `sibon contracts` list the exceptions that leave a function without one.
  They may leave a rule, a function that returns nothing and has an `assert`, between two changes.
  Operations such as `d[k]` still need a proof, a handler or a clause.
- Callers know what a function does from its body, also if it has loops or a contract that says less. Rules about several operations, such as
  "cancelling undoes a reservation", need no contracts: write them as functions with `assert`.
- `sibon test` shows other outcomes that a contract allows only when no run fails, for three functions at a time, and not for functions without `ensures` or
  whose names start with `_`, except special methods. `--fn NAME` and `--json` still show them.
- `sibon check` no longer counts functions without `ensures` as proved. It shows only the first open goal of a function; `--fn NAME` shows
  the others.
- A function without parameters is proved if its only run ends without an error.
- What the contracts of called functions declare may leave a rule, a function that returns nothing and has an `assert`.
- `str(n)` and f-strings need no bound on the number of digits any more. `raise KeyError(n)` takes any immutable value.
- Sums and lengths of comprehensions are known after one element of the source is removed: `del self.items[key]`, `xs.pop(i)`.
- If a loop needs more, `sibon check` reports only the goals that stay open with the clauses that it found.
- `@property`, `@classmethod`, `@staticmethod`, `Self`, methods of Enum classes, `x is Color.RED`, `del d[k]` and `del xs[i]`
  are part of the language, and `list.index`, `list.remove` and `tuple.index` can be proved.
- A class can define `__len__`, `__getitem__`, `__contains__`, `__str__`, orderings and operators such as `__add__`.
- A class can have an `__init__` with a contract instead of `@dataclass`. It has to give every field a value, and `==` is
  rejected for its objects.
- Examples in specifications are computed: `assert total((1, 2, 3)) == 6`, also for recursive functions and for `sorted`.
- Lemmas are proved by induction without a call of the lemma itself.
- Callers can rely on the subscripts in a promise: `ensures(lambda r: d[k] == r)` says that `k` is a key.
- `defaultdict` is part of the language. The checker knows that reading a missing key adds it.
- A class can have a base class, abstract or not, in the same module, and override its methods. Calls through the base are
  proved for every subclass.
- An exception class can have another one as its base, such as `class ConfigError(ValueError)`.
- If every class of a union has a method or a field, `x.name` works without `isinstance` or `match`.
- More of `str`: `partition`, `ljust`, `zfill`, `title`, `splitlines` and others, a start and an end in every search, formats
  such as `f"{n:,}"`, and `s[::-1]`. Programs can raise `TypeError`, `LookupError`, `NotImplementedError` and `RuntimeError`.
- Data classes no longer need `slots=True`. `Optional[X]` and `Union[X, Y]` mean `X | None` and `X | Y`.
- Conditions can be numbers, texts, containers and optional objects, and `a or b` gives an operand: `if xs:`, `name or "nobody"`.
  `if n:` for an `int | None` is rejected, because it mixes up `None` and 0. Contracts still take only `bool`.
- A module can have lists and dictionaries as constants, such as `PRICES = {"tea": 3}`. Nothing can change them.
- A call that changes an object can be part of an expression if Python evaluates it first, as in
  `return d.pop(k, None) is not None`.
- `a, b = line.split("=")`: a list, a text or a tuple of any length can be unpacked. The number of parts has to be proved.
- `d.setdefault(k, []).append(x)` and chains such as `a == b == c` are part of the language.
- `int(s)` is known to succeed after `s.isdecimal()`, or after `s.isascii() and s.isdigit()`.
- Annotations can be in quotes, as in `other: "Meeting"`.
- Contracts can copy parts of mutable objects, as in `self == replace(old(self), stock=self.stock)` or
  `rows == old(rows) | {key: old(rows)[key] + [x]}`.
- `sibon contracts` prints a module without the bodies that are proved, which is what a person has to read. With
  `--against REVISION` it prints what is different from a git revision, and exits with 1 if anything is.
- `sibon test` shows where a contract says too little: a call, what it returns, and another result that the contract allows. For a
  function with capabilities it also shows what they answered.
- `sibon check` counts the functions without `ensures`, for which only the absence of errors is proved.
- `sibon test` says how many calls it made if a search ends early, and why.
- Messages use the names in the source if two modules define the same name.

## 0.2.0a1 (2026-12-28)

First public version, as source only. The project was called Adder until 28 December 2026, and older commits use that name.

- The language is described in the [reference](docs/reference.md). [Known limits](docs/limits.md) lists what is missing.
- `sibon check` reports errors in syntax, types and ownership. With `--level L3` it also tries to prove contracts, and
  shows a failing call if it finds one. `--suggest` looks for missing loop invariants.
- `sibon test` runs functions on small and random arguments, and `sibon fix` applies simple rewrites.
- `sibon.guard.guarded` checks calls that come from ordinary Python.
- `sibon skill` prints a guide for coding agents.
