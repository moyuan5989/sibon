# Adder

一门验证优先的语言：语法是 Python 3.15 的严格子集，语义是自己定义的，程序不经转换就能在 CPython 上运行。设计见 `docs/DESIGN.md`，实施计划见 `docs/PLAN.md`。

现在能用的只有语法级的子集检查（L0 的第一层）。类型、所有权、契约和证明都还没有检查。

```sh
uv venv --python 3.15 .venv
uv pip install --python .venv/bin/python -e . pytest pyright mypy
.venv/bin/adder check examples        # 报告不在子集里的写法
.venv/bin/adder fix --diff examples   # 能机械改写的，给出改写
.venv/bin/adder rules S111            # 解释一条规则
.venv/bin/python -m pytest
```

目录：`src/adder/` 是用户代码 import 的词汇，`src/adder/tool/` 是检查器，`conformance/` 是一致性测试和漏洞语料库，`skills/adder.md` 是给 agent 的技能文件，`docs/decisions/` 记录实现时对设计的解释。
