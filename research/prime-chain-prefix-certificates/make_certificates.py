from functools import lru_cache
from pathlib import Path
from time import monotonic

from probe import prime


def make_case(n, depth_limit):
    bound = 2 * n
    seed = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
    rows = {}

    @lru_cache(maxsize=None)
    def matching_prefix(x, y, length):
        if length == 2:
            return () if (x, y) == (2, 3) else None
        low = max(2, 2 * x - y - bound)
        high = min(x - 1, 2 * x - y + bound)
        for previous in range(low, high + 1):
            if not prime(previous):
                continue
            prefix = matching_prefix(previous, x, length - 1)
            if prefix is not None:
                return prefix + (y,)
        return None

    @lru_cache(maxsize=None)
    def visit(depth, x, y):
        for length in (depth + 1, depth):
            prefix = matching_prefix(x, y, length)
            if prefix is not None:
                return prefix

        low = max(y + 1, 2 * y - x - bound)
        high = 2 * y - x + bound
        successors = [z for z in range(low, high + 1) if prime(z)]
        if successors and depth >= depth_limit:
            raise ValueError(f"n={n} depth={depth} uncovered pair {(x, y)}")
        rows[depth, x, y] = [(z, visit(depth + 1, y, z)) for z in successors]
        return None

    assert visit(3, 3, bound + 5) is None
    declarations = []
    for (depth, x, y), row in rows.items():
        name = f"row_{depth}_{x}_{y}"
        body = [f"private def {name} : ForkRow := ["]
        for z, prefix in row:
            witness = "none" if prefix is None else f"some {list(prefix)}"
            body.append(f"  ({z}, {witness}),")
        body.extend([
            "]", "",
            f"private theorem cover_{depth}_{x}_{y} : Covered {bound} {depth} {x} {y} := by",
        ])
        pending = [z for z, prefix in row if prefix is None]
        body.extend([
            f"  apply cover_of_checked_fork (fun z => (sieve_iff_prime z).mp) "
            f"(by decide) {seed}",
            "    (walk_of_check (fun z => (sieve_iff_prime z).mp) (by decide +kernel)) (by decide)",
            f"    (pending := {pending}) (row := {name}) (by decide +kernel)",
        ])
        if pending:
            body.extend([
                "  intro z hz",
                "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz",
            ])
            if len(pending) == 1:
                body.extend(["  subst z", f"  exact cover_{depth + 1}_{y}_{pending[0]}"])
            else:
                body.append("  rcases hz with " + " | ".join("rfl" for _ in pending))
                body.extend(f"  · exact cover_{depth + 1}_{y}_{z}" for z in pending)
        else:
            body.extend(["  intro z hz", "  simp at hz"])
        declarations.append("\n".join(body))

    cases = "\n\n".join(declarations)
    preface = "import ExactPrefixCover\n\nopen PrimeChainCover\n\n"
    statement = f"""theorem equal_lengths_{n} (t : ℕ) :
    length181437 {bound + 1} t ↔ length181437 {bound} t :=
  cover_from_exceptional (by decide) cover_3_3_{bound + 5} t

#print axioms equal_lengths_{n}
"""
    Path(f"Case{n}.lean").write_text(preface + cases + "\n\n" + statement)
    replacements = sum(prefix is not None for row in rows.values() for _, prefix in row)
    print(f"n={n} branch_states={len(rows)} checked_attachments={replacements} "
          f"maximum_branch_depth={max(depth for depth, _, _ in rows)}")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, nargs="+")
    parser.add_argument("--depth", type=int, required=True)
    args = parser.parse_args()
    start = monotonic()
    try:
        for n in args.n:
            make_case(n, args.depth)
        print("reason=each selected node is covered or has no successors")
    finally:
        print(f"elapsed_seconds={monotonic() - start:.3f}")
