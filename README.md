# Adder

一门验证优先的语言：语法是 Python 3.15 的严格子集，语义是自己定义的，程序不经转换就能在 CPython 上运行。设计见 `docs/DESIGN.md`，实施计划见 `docs/PLAN.md`。

能用的部分：子集、类型和所有权检查（L0）；执行契约并寻找反例；用 Z3 证明契约（L3）。验证器还不支持 `Callable`、`key=` 和多数文本方法，遇到时报 `unsupported`。`async` 只有语法检查。

```sh
uv venv --python 3.15 .venv
uv pip install --python .venv/bin/python -e . pytest pyright mypy
.venv/bin/adder check examples        # 报告不在子集里的写法
.venv/bin/adder fix --diff examples   # 能机械改写的，给出改写
.venv/bin/adder rules S111            # 解释一条规则
.venv/bin/adder test examples/search.py               # 用小实参和随机实参运行，检查契约
.venv/bin/adder check --level L3 examples/search.py   # 证明契约；证不出时给反例
.venv/bin/python -m pytest
```

和普通 Python 一起用（样例 `examples/interop/`）：

- Adder 调用库：写一个 `@trusted` 函数，函数体是任意 Python，契约是假设。`adder check` 列出这些假设，`adder test --run-trusted` 用随机实参测试它们。这个选项会以你的权限运行函数体，没有沙箱。
- 普通 Python 调用 Adder：直接 import。`adder.guard.guarded(f)` 在调用前检查实参的类型、`requires` 和共享。证明只对合格的实参成立。

```sh
.venv/bin/adder check --level L3 examples/interop
.venv/bin/adder test --run-trusted examples/interop/payout.py
echo '{"cents": 100, "shares": {"ada": 1, "bob": 2}}' | .venv/bin/python examples/interop/main.py
```

目录：`src/adder/` 是用户代码 import 的词汇，`src/adder/tool/` 是检查器，`conformance/` 是一致性测试和漏洞语料库，`skills/adder.md` 是给 agent 的技能文件，`docs/decisions/` 记录实现时对设计的解释。
