"""Exceptions of the library."""
from __future__ import annotations


class BrokenContract(Exception):
    """The function does not accept these arguments, and has not been called. Or a capability broke its own contract."""
