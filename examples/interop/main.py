"""Ordinary Python that calls verified code.

    echo '{"cents": 100, "shares": {"ada": 1, "bob": 2}}' | python examples/interop/main.py
"""
import sys

import payout
from sibon.guard import guarded

# The proof of `split` holds for the arguments that it accepts, so check them where they come from unverified code.
split = guarded(payout.split)


def main() -> None:
    try:
        request = payout.read_request(sys.stdin.read())
    except ValueError as error:
        sys.exit(f"bad request: {error}")
    for share, cents in zip(request.shares, split(request.cents, request.shares), strict=True):
        print(f"{share.name}: {cents}")


if __name__ == "__main__":
    main()
