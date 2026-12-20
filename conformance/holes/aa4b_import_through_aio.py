# adder: 2027
# id: AA4b
# title: a module reachable through adder.aio is importable by name
# source: docs/research/06_async_review.md AA4
# cause: name-binding
# stage: L0
# expect: S104
# fix: DESIGN 4.1, the import whitelist admits exported names (__all__), not every attribute
# cpython: from adder.aio import asyncio succeeds and yields create_task
# model: no such name
from adder.aio import asyncio
