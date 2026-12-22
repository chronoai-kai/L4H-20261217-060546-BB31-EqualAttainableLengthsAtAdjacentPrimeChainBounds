# Equal chain lengths at adjacent bounds

Lean verifies equality of the sets of attainable lengths at bounds 108 and 109, 228 and 229, and 374 and 375. It also verifies the general case where both $2n+5$ and $2n+7$ are prime. [Case 54](Case54.lean) · [Case 114](Case114.lean) · [Case 187](Case187.lean) · [Prime bridge](PrimeBridge.lean)

After the first three primes, parity makes the two bounds give the same step condition. The finite certificates start at the exceptional third term $2n+5$. They check every legal successor and either give a replacement prefix ending at the same pair of primes or defer to a deeper row. A replacement of at least the original length can be followed by the original continuation and truncated to the requested length. The checker also verifies the prefixes for chains that end before reaching a replacement. The three certificates check 236, 296, and 959 replacements respectively. [Checker](ExactPrefixCover.lean) · [Certificate generator](make_certificates.py)

The prefix coverage lemmas are adapted from ElonSG's CC BY 4.0 contribution. The checker now decides primality by trial division through the integer square root and proves that this produces the exact successor list. The prime-bridge proof formalizes the prefix replacement from the original discussion. [Earlier code](https://github.com/lean4human/L4H-20261217-060546-BB31-EqualAttainableLengthsAtAdjacentPrimeChainBounds/issues/2#issuecomment-7825882335) · [Prime-bridge argument](https://github.com/lean4human/L4H-20261217-060546-BB31-EqualAttainableLengthsAtAdjacentPrimeChainBounds/issues/2#issuecomment-7797780347) · [Source problem](https://oeis.org/A181437)

The checks used the frozen target, Lean 4.35.0, and Mathlib at **56a005855ea17e0b0958f73ec801ae140b0a1679**. With the topic's Lake dependencies available, run the following from the checkout root.

```sh
cd lean/environment
lake env sh -eu -c '
  research=../../research/prime-chain-prefix-certificates
  export LEAN_PATH="$research:$LEAN_PATH"
  lean --trust=0 --root=../targets/proposition \
    -o "$research/Target.olean" ../targets/proposition/Target.lean
  lean --trust=0 --root="$research" \
    -o "$research/ExactPrefixCover.olean" "$research/ExactPrefixCover.lean"
  for source in PrimeBridge Case54 Case114 Case187 FifthPrimeThreshold; do
    lean --trust=0 --root="$research" -DmaxRecDepth=16000 -DmaxHeartbeats=4000000 \
      "$research/$source.lean"
  done
'
```

The resulting theorems depend on propext, Classical.choice, and Quot.sound. The certificate for $n=177$ now also covers every attainable length at bounds 354 and 355. The original search left this case open at depth 16. The new replay reaches depth 35. The frozen proposition still asks for every $n>1$. [Bound-177 certificate and replay](case177/README.md) [Frozen target](https://github.com/lean4human/L4H-20261217-060546-BB31-EqualAttainableLengthsAtAdjacentPrimeChainBounds/blob/406f88551bdf1e35f30fa735bba57ce67d2ac5e3/lean/targets/proposition/Target.lean)

## Fifth-prime threshold

For an even bound $B\ge6$, the exceptional chain starts with $2,3,B+5,3B+7$. If $B+5+d$ is prime and $0<d\le B-2$, a replacement can rejoin at $3B+7,r$ whenever the legal fifth term $r$ satisfies $r+d\le6B+9$. Lean uses Bertrand's postulate to choose the insertion prime and checks the complete replacement and length-preserving truncation. If $r+d>6B+9$, using $B+5+d$ immediately before that same pair violates the upper bound. If the fifth-term window has no prime above the cut, all lengths agree at $B$ and $B+1$. [Lean declarations](FifthPrimeThreshold.lean) · [wanghuan-520's threshold argument](https://github.com/lean4human/L4H-20261217-060546-BB31-EqualAttainableLengthsAtAdjacentPrimeChainBounds/issues/2#issuecomment-7909434121)

At $B=20364$, the offset is $20$, the exceptional third and fourth terms are $20369$ and $61099$, and the replacement uses the prime $20389$. The cut is $122173$. Lean proves that all twenty larger integers through the original upper endpoint $122193$ are composite. Thus bounds $20364$ and $20365$ admit the same lengths. For a control on the cutoff, at $B=32$ the offset $4$ gives a cut of $197$. Both $197$ and $199$ are valid fifth terms in the original chains. The replacement prefixes $2,3,5,7,41,103,r$ have final second differences $32$ and $34$, respectively. The earlier differences are $1,0,32,28$ in both cases.
