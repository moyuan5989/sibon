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

目录：`src/adder/` 是用户代码 import 的词汇，`src/adder/tool/` 是检查器，`conformance/` 是一致性测试和漏洞语料库，`skills/adder.md` 是给 agent 的技能文件，`docs/decisions/` 记录实现时对设计的解释。
