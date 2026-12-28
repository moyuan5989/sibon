# Adder

Adder 是 Python 的一个子集，带一个验证器。你照常写函数，再写明它保证什么。`adder check` 会证明它对所有输入都成立，或者给出一个让它出错的调用。代码仍然是 Python：不用编译就能在 CPython 上运行，其他代码可以直接 import。

下面这个函数有一处错误。文件的第一行表示它是 Adder 模块：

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

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 refuted
seats.py:10:27: refuted rows_needed/postcondition#2: (r - 1) * per_row < people
    rows_needed(0, 1): returns 1
```

没有人的时候它也返回一排；最后一排刚好坐满时，它会多算一排。改成 `return (people + per_row - 1) // per_row` 就通过了：

```console
$ adder check --level L3 seats.py
0 diagnostics in 1 file; functions: 1 proved
```

[语言参考](docs/reference.md) | [示例](examples/README.md) | [已知限制](docs/limits.md) | [可靠性](docs/soundness.md) | [English](README.md)（除本页外，文档都是英文）

> [!WARNING]
> 这是 alpha 版。语言还会变，没有人在生产环境用过，验证器也出过放过错误契约的 bug。重要的东西先不要依赖它。

## 安装

需要 Python 3.15。还没有发布到 PyPI，请从源码安装：

```sh
git clone <本仓库> adder
uv venv --python 3.15 .venv
uv pip install --python .venv/bin/python ./adder
source .venv/bin/activate
```

Z3 求解器会一起装上。

## 从 Python 里调用

运行时 `SPEC` 为假，所以契约几乎没有开销。这也意味着普通 Python 调用时没有人检查 `requires`。在边界上用 `guarded` 来检查：

```python
from adder.guard import guarded
from seats import rows_needed

guarded(rows_needed)(10, 4)     # 3
guarded(rows_needed)(10, 0)     # BrokenContract: requires people >= 0 and per_row > 0
```

反过来，Adder 代码要访问网络、时钟或第三方库时，通过一个带契约的接口参数。见 [`tools.py`](examples/tools.py) 和 [`reservations/`](examples/reservations)。

## 能写什么

整数、字符串、元组、列表、字典、集合、带不变式的数据类、枚举、`match`、异常、泛型、函数作为参数、`async` 和 `gather`，以及多个模块组成的包。

没有浮点数、生成器、`*args` 和继承。每个列表或对象只有一个所有者，两个名字不能指向同一个列表。证明依赖这条规则，它也最需要适应。报错会说明怎么改，简单的改写可以交给 `adder fix`。

主要的工作量在循环：和契约有关的循环需要写不变量。常见的循环可以让 `adder check --level L3 --suggest` 来找。

如果代码由编程 agent 来写，把 `adder skill` 输出的说明给它。`check` 和 `test` 可以输出 JSON。

## 其他工具

- [CrossHair](https://github.com/pschanely/CrossHair) 在普通 Python 里找反例。要检查已有的代码，先用它。它支持的 Python 多得多，但没找到反例通常不等于证明。
- [Nagini](https://github.com/marcoeilers/nagini) 用 Viper 验证带类型标注的 Python，用权限描述谁能访问哪个对象。
- [Dafny](https://github.com/dafny-lang/dafny) 是一门独立的语言，可以编译到 Python 等语言。它成熟得多，能表达和证明的也更多。

Adder 放弃了 Python 的一部分，换来契约里不用谈权限和别名。

如果有函数显示 `proved`，在 CPython 里却不成立，请提 issue，附上模块和那个调用。这类 bug 最优先处理。

## 许可证

[Apache-2.0](LICENSE)
