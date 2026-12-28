# Adder

Adder 是 Python 3.15 的一个子集，用它写的程序可以自动证明正确。你写普通的函数，加上契约；检查器要么证明契约对所有实参成立，要么给出一个让它不成立的调用。同一个文件不经转换就能在 CPython 上运行，任何 Python 程序都可以直接 import 它。

[English](README.md) · [语言参考](docs/reference.md) · [已知限制](docs/limits.md) · [变更记录](CHANGELOG.md)

这是 0.2 版的 alpha，语言还可能变化。

## 快速上手

需要 Python 3.15。Z3 求解器会作为依赖一起安装。

```sh
git clone <本仓库> adder
uv venv --python 3.15 .venv
uv pip install --python .venv/bin/python ./adder
source .venv/bin/activate
```

把下面的内容存成 `seats.py`。第一行表示它是 Adder 模块：

```python
# adder: 2027
from adder import SPEC, ensures, requires


def rows_needed(people: int, per_row: int) -> int:
    """The smallest number of rows in which everybody has a seat."""
    if SPEC:
        requires(people >= 0 and per_row > 0)
        ensures(lambda r: r * per_row >= people)
        ensures(lambda r: (r - 1) * per_row < people)
    return people // per_row + 1
```

要求证明：

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 refuted
seats.py:10:27: refuted rows_needed/postcondition#2: (r - 1) * per_row < people
    rows_needed(0, 1): returns 1
```

没有人的时候不需要座位。把最后一行改成 `return (people + per_row - 1) // per_row`，就证出来了：

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 proved
```

这不是跑过了几个测试，而是对 `requires` 允许的每一对整数都成立。契约没有声明的异常也算错误：去掉 `per_row > 0`，检查器会报告除以零。

从普通 Python 里使用它。证明只对契约允许的实参成立，`guarded` 在调用前检查实参：

```python
from adder.guard import guarded
from seats import rows_needed

guarded(rows_needed)(10, 4)     # 3
guarded(rows_needed)(10, 0)     # BrokenContract: requires people >= 0 and per_row > 0
```

## 语言里有什么

整数、布尔、字符串、元组、列表、字典、集合、数据类、枚举、联合类型和 `match`、异常、泛型函数和泛型类、函数作为实参、模块。通过 `adder check` 的程序，在 CPython 里的行为和证明所用的模型一致。为此，Python 的一些习惯写法是错误，每一条都告诉你改成什么：两个名字指向同一个列表、把非布尔值当条件、浮点数。

`examples/` 里每个部分有一个小模块，全部已证明。

## 给编程 agent 用

```sh
adder skill >> AGENTS.md
```

报错带有改写方法，证不出来时给出会失败的调用，`--suggest` 会寻找缺少的循环不变量并只报告已经证明的，`--json` 输出机器可读的结论。

## 证明依赖什么

- `requires`：Adder 代码里的调用会被检查。普通 Python 里的调用不会，除非用 `guarded`。
- `@trusted` 函数：它们的契约是假设，检查器会逐个列出。
- 检查器本身和 Z3。检查器没有经过证明，只用随机程序和对已证明程序的随机改动测试过。
- `~/.cache/adder` 里的缓存，它保存求解器的回答。在 CI 里请用 `--no-cache`。

一个函数显示 `proved`，行为却和契约不符，是这里最严重的错误。如果遇到，请提交 issue，附上模块和那个调用。

## 文档

`docs/reference.md` 是语言参考，`docs/limits.md` 是已知的缺陷和限制，都是英文。

## 许可证

Apache-2.0，见 `LICENSE`。
