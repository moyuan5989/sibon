# Adder

Adder 是一个面向 Python 子集的验证器。你给带类型的函数写上前置条件和后置条件，`adder check` 尝试证明它们对所有输入都成立。Adder 模块就是普通的 Python 文件，CPython 可以直接运行，其他 Python 代码也可以直接 import。

[语言参考](docs/reference.md) | [示例](examples/README.md) | [限制](docs/limits.md) | [可靠性](docs/soundness.md) | [变更记录](CHANGELOG.md) | [English](README.md)

**状态：实验性。** 各版本之间语言会有变化。验证器曾把不成立的契约判为成立（见[可靠性](docs/soundness.md)），暂时不要用于关键代码。

除本页外，文档目前只有英文。

## 安装

需要 Python 3.15，尚未发布到 PyPI。在仓库目录里执行：

```sh
uv venv --python 3.15
source .venv/bin/activate
uv pip install .
```

## 示例

把下面的代码存为 `seats.py`。第一行标明这是 Adder 模块。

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

两条 `ensures` 的意思是：每个人都有座位；少一排就不够坐。第二条不成立：

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 refuted
seats.py:10:27: refuted rows_needed/postcondition#2: (r - 1) * per_row < people
    rows_needed(0, 1): returns 1
```

只要 `people` 是 `per_row` 的整数倍，`people // per_row + 1` 就会多算一排。改成 `return (people + per_row - 1) // per_row` 后，两条都能证明：

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 proved
```

这个结论对 `requires` 允许的所有整数成立。结果不总是这么明确：如果既找不到证明，也找不到反例，Adder 会报告 `unproved`，这时需要补充循环不变式、断言或引理。

## 从 Python 调用

CPython 会跳过 `if SPEC:` 块，所以直接调用时不检查 `requires`。需要检查时用 `guarded`：

```python
from adder.guard import guarded
from seats import rows_needed

guarded(rows_needed)(10, 4)     # 3
guarded(rows_needed)(10, 0)     # BrokenContract: requires people >= 0 and per_row > 0
```

Adder 代码自己不能打开文件或网络连接。外部服务以参数形式传入，接口上写有契约；第三方库函数用 `@trusted` 包装。用法见 [`examples/interop`](examples/interop) 和 [`examples/reservations`](examples/reservations)。

## 语言

支持整数、字符串、内置容器、带不变式的数据类、枚举、`match`、异常、泛型、以函数为参数、`async` 函数和 `gather`，以及多模块的包。

不支持浮点数、生成器、`*args` 和继承。每个可变值只有一个所有者：执行 `ys = xs` 之后，列表归 `ys`，`xs` 不能再用。证明依赖这条规则。违反规则时 `adder check` 会给出改写建议，其中机械的改写可以由 `adder fix` 完成。

循环通常需要写不变式。`adder check --level L3 --suggest` 会为常见的循环提出建议，只输出它已经证明的那些。

`adder skill` 输出一份给编程 agent 看的语言说明。

## 相关工具

- [CrossHair](https://github.com/pschanely/CrossHair) 用符号输入执行普通的 Python 函数来寻找反例。检查已有代码时它更合适，因为不需要改代码。
- [Nagini](https://github.com/marcoeilers/nagini) 基于 Viper 验证带静态类型的 Python，契约里要写明堆访问权限；Adder 用所有权规则代替。
- [Dafny](https://github.com/dafny-lang/dafny) 是专门为验证设计的语言，可以编译到 Python 等语言。Adder 的契约、ghost 函数和引理沿用了它的做法。

所有权规则来自 Swift 和 Hylo 的可变值语义，证明由 [Z3](https://github.com/Z3Prover/z3) 完成。

## 反馈

欢迎报告问题，尤其是显示 `proved`、在 CPython 里却违反契约的函数。请附上模块和调用方式。

## 许可证

[Apache-2.0](LICENSE)
