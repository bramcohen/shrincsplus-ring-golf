# Warm production tickets and signed adjustments

Use WarmProduct at 726563367 and the production contract supplied
after ChainStatus. Keep the Forward.seed in warmInvoice, including
the zero-live exclusion and chooseRow at 7. No seed is rounded here.
The trace certificates retain their guarded policy and fallback checks.

In Adjusted.Tight.Bulk use the following interface.

```lean
def WarmTail (q : ℕ) (delta : Fin 28 → ℚ) :=
  ∀ i : Fin 28, q < i.val+1 →
    ∃ K : Local, Forward.warmInvoice (2^500) i K ≤ groupedCaps i + delta i

theorem ticket_iff (i : Fin 28) (hi : 3 ≤ i.val+1) (v : ℚ) :
    Tight.Witness (2^500) i v ↔
      ∃ K : Local, Forward.warmInvoice (2^500) i K ≤ v

theorem afterSevenTickets : Funded 7 (936621657791 / 10^9)
```

Unfold Witness and rewrite by warm_invoice at each K. For any
Funded q price with q ≥ 2, apply its definition to now, due, delta
zero through q and the reverse implication of ticket_iff applied
pointwise to WarmTail. This gives the original retainedAt sum bound
price + sum delta + dutyPrice E + 123/1000. Conversely any existing
ticket at the same load gives the forward implication. In particular
GridInvoice.witness gives a tail after four with delta zero through
four and line minus groupedCaps thereafter, conditional on Correct
and Accepted. Keep both the unionFine and all loose l ≤ q checks.

For the concrete prefix start with afterFour at 931712105248 ticks.
Advance at Fin indices 4, 5, 6 in order. Each tick is 10^−9 μG.

| Load | Witness | Price | Old grouped allowance | Increase |
|---|---|---:|---:|---:|
| 5 | FiveTightPool.loadFiveTight | 362714329 | 1428583 | 361285746 |
| 6 | SixPool.loadSix | 670876215 | 11642463 | 659233752 |
| 7 | SevenPool.Packed.loadSeven | 3953141624 | 64108579 | 3889033045 |

Use the missing FiveTightCore and FiveTightPrice from 28cee5e45.
Core is identical at d728cd8a3. The Q5 proof includes allRolls
for every width, step and live count. The Q6 and Q7 tickets use
their own payable and cost bounds. Apply Funded.advance three
times and check the closed rational identity by kernel reduction.
The increase relative to afterFour is 4.909552543 μG. No additional
charge comes from changing evaluation order. The remaining tail
must now be zero-adjusted through seven. Do not also charge the
three differences in that tail. No claim that a zero adjustment
works above seven, or that these prices beat a different route.
