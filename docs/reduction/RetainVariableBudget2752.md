# A variable-cap consumer for grouped retained rows

The low direct group calculation supplies a new upper tariff
per load. Some of those tariffs exceed the original
`pairCap`. The grouped certificate therefore cannot use
`CommonPairRows` and the fixed budget wrapper. This note
gives a precise variable-cap consumer for the same checked
numerator and physical low proof.

## Direct-side comparison

At the RT-14b source `23bac3640`, use the same
`zeroNat` and `directDen` as `SourceFinalCheck2752`.
Let `B : Fin 28 → Nat` be a proposed row cap in
millionths. For each charged load require the exact
integer comparison

```
10^6 * zeroNat t ≤ B t * directDen t.
```

This compares the numerator to the rational cap `B t/10^6`
directly. The old comparison with `directLimit` implies
this one when `B t = pairTicks.getD t.val 0`. Indeed
multiply the old comparison by `10^6`, bound the right
side with the defining floor division, and cancel the
positive factor `2^512`. The converse is unnecessary.
A fresh grouped checker can use the exact cross-product
and avoid the two dyadic scale factors.

The intended Lean statement at the RetainAssembly interface
is the following.

```lean
theorem direct_of_row_amounts (B : Fin 28 → ℕ)
    (h : ∀ t : Fin 28, 3 ≤ t.val + 1 →
      10^6 * zeroNat t ≤ B t * directDen t) :
    directPrice (2^500) jointTable ≤
      ((∑ t : Fin 28, B t : ℕ) : ℚ) / 10^6
```

For the soundness proof, the existing numeral equalities
rewrite `zeroNat` through `sliceNat`, `wordNat`,
`quickNat`, `fusedNat`, `reducedNat`, `packedNat`,
`jointNat`, and `pooledNat` to `directNat`.
The `direct_eq` theorem then identifies
`sourceRow t` with this natural numerator divided by
`directDen t`. Its denominator is positive. Cast the
new cross-product to rationals and divide by the two
positive denominators. At charged loads the existing
`zRow_le_commonPairRow` and `sourceRow_le` prove
`zRow t ≤ sourceRow t ≤ B t/10^6`.
At the other two loads `zRow` vanishes using
`accountRate`. The proposed bound is nonnegative there
because the caps are natural numbers. Sum the bounds
and unfold `directPrice/tableCost/zRow` to interchange
the two finite sums as in `directOfPairRows`. This
gives the displayed statement.

A grouped implementation takes `B t` to be the cap
of the unique block containing `t.val+1`, and zero for
the absent loads. The numerical producer still needs
a proof of the displayed comparison at every admitted
load. Multiplying the block cap by its length prices
the sum after that proof. It does not supply a bound on
the underlying forward distribution or rear tariff.

## Keep the terminal Walk side independent

The new direct comparison need not change the old
three-width Walk claims. Take a separate hypothesis
`∀ t, 6 ≤ t.val+1 → finalWidths t = true`.
Walk-specific equalities such as `finalUnion_eq`,
`scanUnion_eq` and `selectedUnion_eq` reduce the
optimized width expression to the underlying checked
width calculation. Preserve `SourceTriple2752.check_iff`
and all three `firstLimit` values. The old
`checkWidths_iff` and `walk_checked` are the target
adapter. This extraction should rewrite the width checks
directly. Calling `final_sound` would first require the
old direct comparison and would defeat the variable cap.

With `WalkNumerators` available, preserve the existing
`FixedUnit.receipts` application and its
117578906/10^6 upper bound on `dutyPrice`. Apply
`retain_natural` at unit `2^500` to the new direct
total and that terminal proof. The output is
`F + 123/1000`, where `F` is the sum of the grouped
direct millionths plus the terminal amount. Apply
`hM1_of_balance` with this `F`, the chosen certified
`J`, and the chosen certified `L`. The
`123/1000` supplement is applied once, by the existing
retain and balance theorems. The public endpoint and the
coarse physical statements can stay unchanged.

The division and sum comparisons above price the consumer
only. A real size cut must identify which old numerical
producers leave the joint Low and Late closure while
the Walk supplier and physical input guarantees remain.
No incremental bytes are booked against RT-14b. The
statement and the width-only adapter remain to be checked
in Lean and no new build was run.
