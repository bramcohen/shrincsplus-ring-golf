# Pointwise FrontSplit sieve bound

`Uniform2752FrontSplit.split_sieve` has a direct two-step proof. The
first step is the exact cell identity, for `first < 3` and `z < 7`:

```lean
theorem sieve_cell_eq_suffix (q r first z : Nat) (K : Nat → Nat)
    (hf : first < 3) (hz : z < 7) :
    ((sieveRef q r K).getD first []).getD z 0 =
      ((List.range 8).map fun h =>
        suffix first z (HRef q r (capsOf q K)) h).foldl max 0
```

Expand only `sieveRef` and the two in-range `getD` lookups. The outer
row is the `first` entry of `List.range 3`; the inner cell is the
`z` entry of `List.range 7`. The remaining expression is a maximum
over `List.range (CUT + 1)`, and `CUT = 7`. Each mapped term is
definitionally `suffix first z (HRef q r (capsOf q K)) h`. Keep
`HRef` and `capsOf` opaque throughout. Their internal arithmetic is
irrelevant to this equality.

For the second step, `foldl_max_le` says a fold maximum is at most
`B` exactly when its initial zero and every list entry are at most
`B`. The zero inequality is automatic. An entry in the mapped range
has the form `suffix ... h` for `h < 8`. The `fee` hypothesis gives
`suffix ... h ≤ M h + E h`. Applying `foldl_max_le` to the assumed
maximum bound gives `M h + E h ≤ B`. Transitivity yields the claim.

This argument has no cardinality estimate and makes no claim about
the numerical value of `capsOf`. The direct VM error on green-base
`309123b2b0` is an unresolved identifier `capsOf`, since
`Uniform2752FrontSplit` opened `UpperRef` and `ExtraGroup` but not
`ShortRef`, where `capsOf` is defined. The one-line namespace repair
is `af9df34b9fe3cb0cdfd597ab83d925d637a142b5`. The earlier
`whnf` timeout may be downstream of that unresolved identifier;
the cell identity above is the focused proof route if it persists.
