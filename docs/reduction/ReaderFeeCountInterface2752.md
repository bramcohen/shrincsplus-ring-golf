# R.12.3 fee feasibility from the actual suffix launches

The fee part of [ReaderActionOptimum2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/54c5487ed9ba11ec81c29beb6dfb7b2767c1f637/docs/reduction/ReaderActionOptimum2752.md)
fits the existing `MarkCapacity.route`, `feeTotal` and `ReaderLeaf.fullFee`.
The launch stream stays fixed while the bid changes. Use
`Uniform2752NonceMarkRoute`, `Uniform2752NonceTightRoute`,
`Uniform2752NonceTightEdge` and `Uniform2752NonceTightTotal`.

In `ReaderService.MarkCapacity`, for `{sz : ShrincsGolf.Sizes} {q : ℕ}`,
use `Suffix.idx` from the existing fee sum.

```lean
def feeEligible (s : Snap sz) : Prop :=
  match route s with
  | .inl j => j = 6
  | .inr _ => True

theorem full_fee_count (v : Fin q → Snap sz) :
    feeTotal v (fun _ => 7) =
      (↑((Finset.univ.filter
        (fun i : Fin (q - 4) => feeEligible (v (Suffix.idx i)))).card) : ℚ) *
        floorQ
```

To obtain the summand identity, case split on the snapshot and then
on its raw action. For an ask split in the order in `route`.
Unframed padding counts before the cache test. On a nonpadding
unframed miss both the Form branch and the free branch count.
Thus the routed fee with the constant row map is `floorQ` on the
eligible indices and zero elsewhere. The first value follows from
table rows 6 and 7, the second from rows 0 and 11. Splitting the sum
over the eligible index filter leaves the sum of a constant over
that filter, giving the cardinality formula.

In `ReaderLeaf` use the parameters of `Uniform2752NonceTightTotal`
and the existing `pays` definition. A useful exact interface is

```lean
theorem assigned_fee_feasible_iff :
    (∃ r : B × DeskKey → Fin 14,
      pays pg a q tag game atom cost (assigned P r (fun _ _ => False))) ↔
    ∀ i, cost i ≤ fullFee pg a q P tag game atom i
```

For necessity rewrite each supplied paid sum with `total_paid`.
Then apply `MarkCapacity.total_le` to its stream and row map.
For sufficiency choose `r := fun _ => 7`, and rewrite the paid sum
with `total_paid` and the definition of `fullFee`. This shows
simultaneous feasibility on the response family before proving
allocation. The row 7 choice is priced with empty targets by
`FitsRow.empty`. When priced targets are supplied later,
`pays_iff` transports the fee bound to those targets.

To reach `h_suffix_fee`, instantiate the copy index with the initial
slot, the usable grid copy and the proof of its tag. The fixed stream
is the service launch stream for the actual grid observation on the
clean core. The remaining installed premise is the per-copy
comparison of `rowFee` with the eligible count times `floorQ`.
Response replay can supply the comparison by carrying each charged
installed step to its corresponding eligible suffix step. The
statement here leaves that comparison and simultaneous mark
allocation as producer obligations.
