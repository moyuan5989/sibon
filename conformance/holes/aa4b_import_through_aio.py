# sibon: 2027
# id: AA4b
# title: a module reachable through sibon.aio is importable by name
# cause: name-binding
# stage: L0
# expect: S104
# fix: the import whitelist admits exported names (__all__), not every attribute
# cpython: from sibon.aio import asyncio succeeds and yields create_task
# model: no such name
from sibon.aio import asyncio
