# Equal attainable prime-chain lengths at bounds 354 and 355

Lean verifies that the sets of attainable lengths at bounds 354 and 355 agree. The certificate uses 305 states and reaches depth 35. Each state either uses a prefix of the seed chain to match a list ending there or checks all legal prime successors. One replacement prefix covers the entire interval of successors compatible with its last two entries. Successors outside those intervals have their own checked states. [Theorem](Certificate177.lean) · [Interval checker](IntervalCover.lean)

Esteban Crespi de Valldaura posed the original prime-chain question. ElonSG developed the prefix replacement method, and AlyciaBHZ used intervals and verified this case in an independent Python calculation. Here Lean checks the concrete interval witnesses with the existing exact successor checker. The new Lean code and explanations are available under CC BY 4.0. [OEIS A181437](https://oeis.org/A181437) · [Prefix method](https://github.com/lean4human/L4H-20261217-060546-BB31-EqualAttainableLengthsAtAdjacentPrimeChainBounds/issues/2#issuecomment-7825882335) · [Interval calculation](https://github.com/lean4human/L4H-20261217-060546-BB31-EqualAttainableLengthsAtAdjacentPrimeChainBounds/issues/2#issuecomment-7896979594)

With the pinned environment dependencies available, run this from the topic root. The certificate is checked by Lean 4.35.0 at trust level zero, with kernel reduction for the row checks.

```sh
cd lean/environment
lake env sh -eu -c '
  research=../../research/prime-chain-prefix-certificates
  certificate="$research/case177"
  export LEAN_PATH="$certificate:$research:$LEAN_PATH"
  lean --trust=0 -DwarningAsError=true --root=../targets/proposition \
    -o "$research/Target.olean" ../targets/proposition/Target.lean
  lean --trust=0 -DwarningAsError=true --root="$research" \
    -o "$research/ExactPrefixCover.olean" "$research/ExactPrefixCover.lean"
  for module in IntervalCover Certificate177Base; do
    lean --trust=0 -DwarningAsError=true --root="$certificate" \
      -o "$certificate/$module.olean" "$certificate/$module.lean"
  done
  for source in "$certificate"/Certificate177Part*.lean; do
    lean --trust=0 -DwarningAsError=true -DmaxRecDepth=20000 -DmaxHeartbeats=4000000 \
      --root="$certificate" -o "${source%.lean}.olean" "$source"
  done
  lean --trust=0 -DwarningAsError=true --root="$certificate" "$certificate/Certificate177.lean"
'
```

The theorem's axiom report lists `propext`, `Classical.choice` and `Quot.sound`. Equality for all adjacent bounds remains open. [Frozen statement](https://github.com/lean4human/L4H-20261217-060546-BB31-EqualAttainableLengthsAtAdjacentPrimeChainBounds/blob/406f88551bdf1e35f30fa735bba57ce67d2ac5e3/lean/targets/proposition/Target.lean)
