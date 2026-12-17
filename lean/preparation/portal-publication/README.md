# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equal attainable lengths at adjacent prime chain bounds

## Original statement

    For every integer $n>1$ and every integer $t\ge0$, prove that there exists an admissible list of length $t$ for $b=2n+1$ exactly when there exists one of the same length for $b=2n$.

## Source or original work

    Esteban Crespi de Valldaura, OEIS A181437, revision thirty five. The starting primes and the bound on successive gap changes follow the entry and its search rule.

## Definitions and assumptions

    For a positive integer $b$, call a finite list $p_0,\ldots,p_{t-1}$ admissible if it consists of strictly increasing primes, begins with $2,3$ and satisfies $|p_{i+2}+p_i-2p_{i+1}|\le b$ for every $0\le i<t-2$. Primes may be skipped. Length counts both starting terms.
