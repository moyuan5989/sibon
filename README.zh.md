# Sibon

**能证明的 Python。** 写下契约，让 Z3 去证明，同一个文件直接在 CPython 上运行。

Sibon 检查用 Python 子集写的函数。你写明函数接受哪些输入、结果要满足什么条件，`sibon check` 会尝试证明：只要输入符合要求，结果就一定满足条件。如果不满足，它通常能给出一个出错的调用。

代码就是普通的 Python 文件，不用编译，项目里的其他代码也可以照常 import。

[安装](#安装) | [语言参考](docs/reference.md) | [示例](examples/README.md) | [限制](docs/limits.md) | [可靠性](docs/soundness.md) | [English](README.md)

除本页外，文档目前只有英文。

## 示例

一群人需要几排座位？这是 `seats.py`：

```python
# sibon: 2027
from sibon import SPEC, ensures, requires


def rows_needed(people: int, per_row: int) -> int:
    """The smallest number of rows in which everybody has a seat."""
    if SPEC:
        requires(people >= 0 and per_row > 0)
        ensures(lambda r: r * per_row >= people)
        ensures(lambda r: (r - 1) * per_row < people)
    return people // per_row + 1
```

第一行告诉 Sibon 要检查这个文件。两条 `ensures` 要求算出的排数够所有人坐，而且少一排就坐不下。这个写法没满足第二条：

```console
$ sibon check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 refuted
seats.py:10:27: refuted rows_needed/postcondition#2: (r - 1) * per_row < people
    rows_needed(0, 1): returns 1
```

它总会多加一排，哪怕最后一排刚好坐满。把返回语句改成 `return (people + per_row - 1) // per_row`，两条就都能证明：

```console
$ sibon check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 proved
```

这个证明对 `requires` 允许的每一对整数都成立。

如果证不出来，也找不到反例，Sibon 会报 `unproved`。这时可以试着补上循环不变式、断言或引理。

## 安装

需要 Python 3.12 或更高版本。Sibon 还没有发布到 PyPI，请从源码安装：

```sh
git clone https://github.com/moyuan5989/sibon
cd sibon
uv venv --python 3.12
source .venv/bin/activate
uv pip install .
```

如果是 ARM 处理器上的 Linux，Z3 求解器的安装包需要 glibc 2.38 以上（Debian 13、Ubuntu 24.04）。

Sibon 还在实验阶段：升级后，原来的代码可能需要修改；验证器也曾把不成立的契约判为成立。证明依赖哪些前提，见[可靠性](docs/soundness.md)。暂时不要把它用在关键代码上。

## 从 Python 调用

CPython 会跳过 `if SPEC:` 块，所以直接调用时不检查 `requires`。需要检查就用 `guarded`：

```python
from sibon.guard import guarded
from seats import rows_needed

guarded(rows_needed)(10, 4)     # 3
guarded(rows_needed)(10, 0)     # BrokenContract: requires people >= 0 and per_row > 0
```

Sibon 代码自己不能打开文件或网络连接。要用外部服务，先在接口上写好契约，再把服务作为参数传进来，见 [`examples/reservations`](examples/reservations)。要调用第三方库，用 `@trusted` 写一个包装函数，见 [`examples/interop`](examples/interop)。

## 语言

支持整数、字符串、内置容器、带不变式的数据类、枚举、`match`、异常和泛型。函数可以作为参数，`async` 函数可以配合 `gather`，一个包可以分成多个模块。

不支持浮点数、生成器、`*args` 和继承。

最需要适应的是所有权：写了 `ys = xs` 之后，列表归 `ys`，`xs` 就不能再用了。没有这条规则，通过一个名字做的修改，就可能让关于另一个名字的证明失效。违反时 `sibon check` 会提示怎么改，有些地方可以用 `sibon fix` 自动改好。

简单的循环什么都不用写，Sibon 自己会证明计数器不越界、循环会结束。如果合同对结果有更多要求，循环就需要不变式。对常见的循环，`sibon check --level L3 --suggest` 能帮你找出来。

如果用编程 agent 写代码，可以把 `sibon skill` 输出的语言说明交给它。

## 相关工具

- [CrossHair](https://github.com/pschanely/CrossHair) 用符号输入执行普通的 Python 函数，从中找反例。已有的代码更适合用它，因为不用改代码。
- [Nagini](https://github.com/marcoeilers/nagini) 用 Viper 验证带静态类型的 Python。它的契约要写明谁能访问堆的哪一部分，Sibon 靠的是所有权。
- [Dafny](https://github.com/dafny-lang/dafny) 是专门为验证设计的语言，可以编译到 Python 和其他几种语言。

契约、ghost 函数和引理借鉴了 Dafny，所有权借鉴了 Swift 和 Hylo，证明由 [Z3](https://github.com/Z3Prover/z3) 完成。

## 反馈

欢迎报告问题。我们最想知道的是：哪些函数显示 `proved`，在 CPython 里却违反了契约。请附上模块和出错的调用。

## 许可证

[Apache-2.0](LICENSE)
