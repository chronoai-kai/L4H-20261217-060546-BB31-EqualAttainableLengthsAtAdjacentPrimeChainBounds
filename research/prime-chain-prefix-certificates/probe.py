from functools import lru_cache
from math import isqrt
from time import monotonic


@lru_cache(maxsize=None)
def prime(number):
    if number < 2:
        return False
    return all(number % divisor for divisor in range(2, isqrt(number) + 1))


def check(n, max_depth):
    bound = 2 * n

    @lru_cache(maxsize=None)
    def replacement(x, y, length):
        if length == 2:
            return () if (x, y) == (2, 3) else None
        low = max(2, 2 * x - y - bound)
        high = min(x - 1, 2 * x - y + bound)
        for predecessor in range(low, high + 1):
            if prime(predecessor):
                tail = replacement(predecessor, x, length - 1)
                if tail is not None:
                    return tail + (y,)
        return None

    @lru_cache(maxsize=None)
    def cover(x, y, depth):
        for target_depth in (depth + 1, depth):
            prefix = replacement(x, y, target_depth)
            if prefix is not None:
                complete_prefix = (2, 3) + prefix
                assert len(complete_prefix) >= depth
                assert complete_prefix[-2:] == (x, y)
                assert all(prime(p) for p in complete_prefix)
                assert all(a < b for a, b in zip(complete_prefix, complete_prefix[1:]))
                assert all(abs(a + c - 2 * b) <= bound for a, b, c in zip(
                    complete_prefix, complete_prefix[1:], complete_prefix[2:]))
                return None, depth
        lo = max(y + 1, 2 * y - x - bound)
        hi = 2 * y - x + bound
        children = [z for z in range(lo, hi + 1) if prime(z)]
        if not children:
            return None, depth
        if depth >= max_depth:
            return (x, y, children[0]), depth
        deepest = depth
        for z in children:
            failure, reached = cover(y, z, depth + 1)
            deepest = max(deepest, reached)
            if failure is not None:
                return (x,) + failure, deepest
        return None, deepest

    if not prime(bound + 5):
        return "composite third", None, 0, 0
    if not prime(3 * bound + 7):
        return "composite fourth", None, 0, 0
    if prime(bound + 7):
        return "prime bridge", None, 0, 0
    failure, depth = cover(bound + 5, 3 * bound + 7, 4)
    return "exceptional pair", failure, depth, cover.cache_info().currsize


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("upper_n", type=int)
    parser.add_argument("max_depth", type=int)
    args = parser.parse_args()
    start = monotonic()
    counts = {}
    failures = []
    try:
        for n in range(2, args.upper_n + 1):
            category, failure, depth, states = check(n, args.max_depth)
            counts[category] = counts.get(category, 0) + 1
            if category == "exceptional pair":
                print(f"n={n} deepest={depth} visited={states} unresolved={failure}",
                      flush=True)
            if failure is not None:
                failures.append(n)
        print(f"n=2..{args.upper_n} categories={counts} unresolved={failures}")
        print("reason=screen reached the requested upper n")
    finally:
        print(f"elapsed_seconds={monotonic() - start:.3f}")
