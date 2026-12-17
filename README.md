# Equal attainable lengths at adjacent prime chain bounds

## Original statement

For every integer $n>1$ and every integer $t\ge0$, prove that there exists an admissible list of length $t$ for $b=2n+1$ exactly when there exists one of the same length for $b=2n$.

## Source or original work

Esteban Crespi de Valldaura, OEIS A181437, revision thirty five. The starting primes and the bound on successive gap changes follow the entry and its search rule.

## Definitions and assumptions

For a positive integer $b$, call a finite list $p_0,\ldots,p_{t-1}$ admissible if it consists of strictly increasing primes, begins with $2,3$ and satisfies $|p_{i+2}+p_i-2p_{i+1}|\le b$ for every $0\le i<t-2$. Primes may be skipped. Length counts both starting terms.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Lengths of increasing prime sequences with bounded second differences

https://raw.githubusercontent.com/oeis/oeisdata/4061f521d552fb414d05d1b7d3d77ef55902cbfb/seq/A181/A181437.seq

File SHA-256: b4ec45d93b5aa3bc488e01625018cec15832a90c0ba7cec1b7bd88c6b532314e

Comparison of consecutive bounds, line 4

%C A181437 For n > 1, a(2n + 1) = a(2n) because after the primes (2,3,5), all second differences are even numbers.
