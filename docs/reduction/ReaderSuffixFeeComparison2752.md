# Installed suffix fee comparison at the charged indices

The concrete fee field in `ReaderInstalledSuffixBill2752` uses
`rowFee (LiveFees.r6Row S.B GD ⟨i.1, hu⟩) (Q - 6)`.
On the desk side, `panels` is `ReaderLeaf.physical`, and
`ReaderLeaf.paidTag` abbreviates `p.physical.tag pg a q`.
Thus the comparison uses the same `ServiceTag.rateSum` as the row 7
optimum. There is no change of tag evaluator at that seam.

In `ReaderService.MarkCapacity`, using the names from
`Uniform2752NonceTightEdge` and `ReaderLiveFees2752`, the comparison
can be proved with a premise only at charged steps.

```lean
theorem rowFee_le_fullFee_of_charged
    {sz : ShrincsGolf.Sizes} {q : ℕ} (v : Fin q → Snap sz)
    (r : ℕ → Fin 14)
    (charged : ∀ i : Fin (q - 4), 0 < (actionTable2752 (r i.val)).fee →
      route (v (Suffix.idx i)) = Sum.inl 6 ∨
        ∃ k, route (v (Suffix.idx i)) = Sum.inr k) :
    rowFee r (q - 4) ≤ feeTotal v (fun _ => 7)
```

Convert the `rowFee` range sum into the `Fin (q - 4)` sum with
`Fin.sum_univ_eq_sum_range` in reverse. Compare summands. A strictly
positive installed price has one of the two routes in `charged`.
For either route the constant row map gives `floorQ`, by row 6
or row 7 of `actionTable2752`. Apply `(table_bounds _).2.1` to the
installed row. At an index where the installed price is at most zero,
the routed fee is nonnegative by the table validity field, after
cases on the route. Sum the comparisons.

Instantiate `q := Q - 2`. The identity `Q - 2 - 4 = Q - 6` holds
in natural numbers, including a short horizon. Take `v` from the
actual launch stream of the leaf at the initial slot and observation
in `h_suffix_fee`. The target at desk index `Suffix.idx i` then
corresponds to suffix index `i`. For the constant active row 7
desk the fee sum is the right hand side by `total_paid`, and
`fee_independent` transports it to any chosen targets on that row
map.

Full response replay is a sufficient producer for `charged` when
combined with the physical charged-step eligibility rule. The
comparison itself uses only the inclusion of charged steps in the
eligible desk positions. It leaves the installed inclusion as a
premise and imposes no equality on fees at uncharged positions.
