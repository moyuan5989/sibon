# adder: 2027
# id: AA4b
# title: a module reachable through adder.aio is importable by name
# source: review of the async design
# cause: name-binding
# stage: L0
# expect: S104
# fix: the import whitelist admits exported names (__all__), not every attribute
# cpython: from adder.aio import asyncio succeeds and yields create_task
# model: no such name
from adder.aio import asyncio
