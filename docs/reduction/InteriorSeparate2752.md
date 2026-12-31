# Interior fallback with independent case checks

Use History at 13f413ef6, with the opens of InteriorQuotas. For
independent evaluations the existential kernel belongs inside the
pair. Only its values on the cases of that pair enter the bill.

```lean
theorem separate_tickets
    (data : ∀ (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1),
      ∃ (rate : ℕ) (f : Kernel),
        let q := i.val+1
        let S := fromTickets k q lo i.isLt (menuAt q rate)
        (∀ c ∈ cases selected k q, Nonempty (SourceCheck S c f)) ∧
        pairY f k q ≤ quota k q) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2
```

Follow grouped_tickets with cs75 and total75.le. In the local
obligation take rate, f, cert, cap from data. Use unroundedPair on
the indicated S and cert. Its right side is handoff times exactPair.
By quota_iff applied to pairY, using the right disjunct cap, exactPair
is at most cs75 definitionally after unfolding denom and exactPair.
Multiply by nonnegative handoff and compose. The spill and final
linear inequality are unchanged. This route needs no grant table.

For mixed use, any single fibre in proposal_tickets can instead be
discharged independently, leaving other fibres pooled.

```lean
theorem separate_members (k : Fin 3) (q : ℕ) (S : Source k q)
    (s : Finset (Bool × ℕ × ℕ)) (f : Kernel) (n : ℕ)
    (cert : ∀ c ∈ s, Nonempty (SourceCheck S c f))
    (cap : (∑ c ∈ s, f k q c (previous k q c)) ≤ n) :
    (∑ c ∈ s, ∑ x ∈ S.family.toPaths.members selected c,
      avg (fun a => avg (S.family.toPaths.mass x a))) ≤
      handoff * ((n : ℚ) / denom k q)
```

First take n equal to the sum. Expand Nat.cast_sum, Finset.sum_div
and Finset.mul_sum. Apply sum_le_sum and rewrite the inner member
sum backwards by S.family.toPaths.average selected c. Take a check
from cert and use its bound, unfolding kernelCost and denom. For
larger n apply monotonicity using cap cast to rationals, positivity
of denom and nonnegativity of handoff. Specialize s to the filtered
cases and n to the decoded grant for that key. The same S must serve
every fibre of the pair. In particular different choices of the
ticket rate on different fibres cannot be combined by this lemma.

Neither argument obtains SourceCheck from an integer. The eval field
requires a successful roundedValue and the remaining fields still
require the physical inequalities and coverage.

## Independent replay

Run at repository root. The first line is shared with InteriorShares2752.

```sh
python3 -I -B docs/reduction/scripts/InteriorPool2752.py --bills > bills.log
python3 -I -B docs/reduction/scripts/InteriorSeparate2752.py > individual.log
python3 -I -B docs/reduction/scripts/InteriorSeparate2752.py bills.log individual.log
```

The second command uses the strict terminal and blend with the
original evaluator, without prefix sharing. The third takes every
expected case exactly once, checks the paired digest of pooled and
separate numerators on each group, and checks the separate ceiling
at each load and width. It compares separate group sums against the
grants obtained by normalizing shares derived solely from the pooled
sums. Each summary row gives the number of comparisons, minimum
integer slack, count below zero and count at zero.

Using only independent checks removes the need for a proposal table,
but gives up the 41,758,452 product reduction of InteriorPool2752.
At the illustrative 10 μs per product this costs about 418 s. No
build time or source saving is inferred for the mixed route.

All 9,704 individual records (SHA256
`49d12adea3f249f4718a7dd917f178984eec151183de38779632780606b695ca`)
matched their paired digests after aggregation. All 75 quotas and
all 631 grants strictly exceed their separate totals. Both lists
have minimum slack 5,162,284,445,889,980,532,859 in numerator units.
Units differ across pairs. The comparison output has three lines
and SHA256
`ae5c1bf61bd418a7affbd26afe049a94c1809e2be48adc89ca3746ff55503fc9`.

Thus the same grant word works numerically for any selection of
whole groups to evaluate separately, since each grant covers both
versions. The digest comparison is a replay check. It supplies no
Lean witness of the evaluations or their physical interpretation.
