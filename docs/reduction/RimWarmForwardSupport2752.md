# Warm forward pricing on the sound support

The supplied-deck forward price has a return path through the old survey.
`ShiftPass` imports `ShiftInvoice`, even though `singleCost` and
`singleUpper` use the generic action and the duty-band selector. The
invoice imports `ShiftWarm` and `ShiftLite`. The historical survey still
needs that invoice. The supplied-deck evaluation can use the generic
action with the actual duty-band selector and keep the catalogue ledger
needed by `singleRateBound`.

The forward evaluator should expose `forwardRate`, `forwardEq`,
`measuredFor` and `measuredForBound` together, before the old `measured`
and `measuredBound` specializations at `naturalDeck gridUnit`. The
specializations still use that deck. In particular, a consumer of the
old numerical deck also reaches `ShiftLite` through `ShiftMenu` and
`ShiftPool`. Check the package against a matched baseline to quantify
which imports the new entry point actually removes.

## Compare supplied decks only on the forward support

For an alternative deck `E` and a reference deck `F`, the comparison
needed to reuse a forward price is

```lean
theorem singleCost_le_on_sound {u q : ℕ} {A : PairCharges}
    {D : EndCharges} (ledger : Accounts u q A D)
    {E F : Fin 11 → Marked → ℚ}
    (order : ∀ b : Fin 11, b.val ≤ 7 → ∀ s, Sound s q → E b s ≤ F b s)
    (p : ℕ) {s : Marked} (sound : Sound s q) :
    singleCost u q A E p s ≤ singleCost u q A F p s
```

Induct on `p` while generalizing the marked state. At zero use `order`
at date seven. In the step put `b = 7 - (p + 1)` and compare the
invoice at `b` by `order`. Compare the two successor sums by
`planOrder (currentPos u b) sound`. It suffices to compare a row at
`n,t,c` under `Reach s q n t c`. The stopped row `26 ≤ n` is zero on
both sides. In a continuing row the sum includes precisely
`j ≤ s.base.lit + n`. The premises for `ledger.safe` follow from
`b.val < 8`, `Reach` and `Reach.fit`. Both of its two coefficients
are nonnegative, since each dominates a maximum with zero.

For the false coefficient the successor uses `z = 0`, so
`Sound.advance` proves the induction premise at every included `j`.
For the true coefficient and `j < s.base.lit + n`, the successor
uses `z = 1` and `Sound.advance` applies with the boundary implication
vacuously satisfied. At `j = s.base.lit + n` the true coefficient is
zero by `ledger.stop`. Drop this product on both sides before using
the induction hypothesis. A proof that tries to apply the induction
hypothesis to the corresponding successor without the coefficient
guard would require an unavailable `Sound.advance` premise.

Apply this result at the opening states of `singleRate`, where
`j ≤ q` follows from membership in `range (q + 1)` and all marks
are zero. Use the same `ChainRim.ledger` as `singleRateBound`, at
unit `2^500` and the existing catalogue, for every valid load
`3 ≤ q ≤ 28`. The two smaller loads contribute zero. The positive
width, root weights, unit caps and common prices preserve the order.
`forwardEq` then gives `measuredFor E t ≤ measuredFor F t` for each
load index `t`. Only the pointwise comparison at `Sound` states and
dates through seven is needed for this order. The separate
`measuredForBound` still consumes nonnegativity of the priced deck.

To reuse old receipts, expose their aggregate as
`(∑ t, measured t) ≤ 117578906 / 10^6` before applying `measuredBound`.
This is the existing finite-sum part of `source_walk`. The inequality
for `dutyPrice (naturalDeck gridUnit)` alone would not suffice to
bound the larger forward evaluator. With the aggregate available,
an alternative nonnegative deck under the reference on the sound
support can reuse the receipts. Its `Due guide E` proof remains a
separate input to `retainOfCommonDeckBudget`.
