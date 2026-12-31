# The two sums in ReaderResidual2752

Use 9d3caf2bf193831e601d94e6fdfa92e02305ae5e. The existing
card_lt_pairs proof already separates the count from the tape law.
The population theorem takes a tape bound and needs no count of its
own. The useful reduction is to reuse the finite interval cardinality
and sum bounds in place of the local bijection and repeated sums.

In Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed retain

```lean
theorem sum_range_double (m : ℕ) : 2 * (∑ i ∈ range m, i) = m * (m - 1)
theorem card_lt_pairs (N : ℕ) :
    (univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card = N * (N - 1) / 2
theorem tape_linked_sum {N : ℕ} (hN : N ≤ 2^127) (L : Tp N → Prop)
    (Nonterm : Fin N → Tp N → Prop)
    (PairEv : Fin N → Fin N → Tp N → Prop)
    (hcov : ∀ d, L d → (∃ i, Nonterm i d) ∨ ∃ v u : Fin N, v < u ∧ PairEv v u d)
    (hnt : ∀ i : Fin N, (∑ d : Tp N, ind (Nonterm i d)) ≤
      Short2755.Windows.floorQ^2 * (Fintype.card (Tp N) : ℚ))
    (hpair : ∀ v u : Fin N, v < u → (∑ d : Tp N, ind (PairEv v u d)) ≤
      Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp N) : ℚ)) :
    (∑ d : Tp N, ind (L d)) ≤
      (Fintype.card (Tp N) : ℚ) * (6 * (N : ℚ) * Short2755.Windows.floorQ^2)
```

For each second coordinate j the contributing first coordinates form
Iio j in Fin N, of size j.val. Sum over j by sum_range_id. Its doubled
version follows directly from sum_range_id_mul_two. This includes N=0
and N=1 since all subtractions in the count are natural.

Fix a tape. Each sum of indicators is nonnegative. When L holds, one
of the two sums has a named term equal to one by hcov. Bound that term
by its own sum and add the other nonnegative sum. Otherwise zero
suffices. Sum over tapes and commute both sums. Apply sum_le_card_nsmul
to each family, with hpair restricted by filter membership. Write D
for the tape count, F for floorQ and C for the strict pair count.
The resulting bound is D times (N F² + C F² (h2_2752 + 3 h3_2752)).
Now apply linked_scalar_bound using nonnegativity of D. No disjointness
or division by the size of either family is used.

## Reader marker variant

At cca222e11e1a55a0d2e85a78080825726aefd9e3 the block from
sum_range_double up to the population-level documentation is
byte-identical to 9d3caf2bf. Apply the same argument to this smaller
module. Its existing axiom report already covers all three theorems.
Keep ReaderPopSuppliers2752 as an additional root.
