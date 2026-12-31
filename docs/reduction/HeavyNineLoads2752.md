# H3 from nine physical loads

Replace the final-date supplier by a comparison between two numbers of helper tickets. This route changes the final allowance in large_rows. It does not prove the original 408 pointwise caps. It needs only nine eight-date estimates and spends part of the margin in [HeavyBillParts](../../src/Uniform2752HeavyBillParts.lean).

## Extra-ticket inequality

With the opens of [LargeCut](../../src/Uniform2752LargeCut.lean), the intended Lean statement is

```lean
theorem later_extend (k : Fin 3) (n m j : ℕ)
    (le : n ≤ m) (lo : 36 ≤ j) (hi : j < 44) :
    prob n (deepAt j k n) ≤
      (2048 / 2043 : ℚ) ^ (m - n) * prob m (deepAt j k m)
```

Fix a target and n helpers satisfying [deepAt](../../src/Alias29ContactsPartition.lean). Under adjoining any helper the old indices embed unchanged. Visited, Sent and GoodSend preserve their existential witnesses. Joined is monotone by induction on its depth, using the two old branches separately. Thus Valid is monotone. Each disjunct of [Guard](../../src/Alias29ContactsGuard.lean) preserves its witnesses, including the witness for each v in the universal clause. Consequently regularity persists. Both Direct and Immediate at each earlier date are also monotone. The only dangers are the two negative tests at j in [First](../../src/Alias29ContactsRepair.lean).

Let S be the target sibling at j. Since Immediate fails, choose one bit b for which none of the old positions at j+1 is a parent of step S b. Exclude the following visits by the new ticket.

* At j exclude both parents of S. This prevents a new GoodSend even without a rank test.
* At j+1 exclude S and both parents of step S b. This prevents both a new direct visit and the missing immediate witness.

There are at most five tests. In fact S is already one of the last two parents, but the coarser bound suffices. The parent list is complete by [parents](../../src/Uniform2752InteriorFoldCover.lean), taking the known incoming edge at each site. Both dates are between 7 and 44 inclusive. By [visit_rate and late_ceiling](../../src/Uniform2752MarkedVisits.lean) each test has probability at most 1/2048 under a fresh uniform ticket. The union bound leaves at least 2043/2048. No independence among these tests is used.

For an old bucket missing the event use the trivial nonnegative lower bound. Otherwise the conditional expectation of the enlarged indicator is at least 2043/2048. Average first over the fresh ticket, then over the fixed target and old bucket. The equivalence splitting a function on Fin (n+1) into its restriction to the first n indices and its last value preserves uniform counting. This proves the single increment. Iterate using positivity, with equality at zero increments. This comparison concerns the physical draw before applying any cutoff or history encoding.

## Aggregate calculation

For width index k put J = Ico 36 44 and M(k,n) = LargePort.mass J k n. For each row [a,b] below require only

    W(k,b) M(k,b) ≤ C.

Take C equal to the sum of the eight installed dateCap values at b. Apply later_extend for each j, sum, multiply by W(k,n) and sum over a ≤ n ≤ b. All endpoint weights are positive by their stored positive pooled entries. The charged integer is the ceiling of

    C × Σₙ pooled(k,n) × 2048^(b−n) / (pooled(k,b) × 2043^(b−n)).

All common factors of W cancel at fixed k. For a division-free certificate multiply by pooled(k,b) × 2043^(b−a) and compare the sum with terms C × pooled(k,n) × 2048^(b−n) × 2043^(n−a). No lower comparison is needed.

| Width | a | b | C | Charged ticks | Emissions | Runs | Block products |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 29 | 30 | 19299252 | 77379054 | 18639306 | 9584445 | 658020 |
| 16 | 31 | 33 | 2249814 | 33605218 | 17721235 | 9227219 | 636681 |
| 16 | 34 | 39 | 11514 | 11248191 | 15010183 | 8087134 | 568668 |
| 16 | 40 | 45 | 180 | 353304 | 11072902 | 6277849 | 456688 |
| 32 | 29 | 31 | 5824982 | 67279995 | 17852008 | 9284804 | 639439 |
| 32 | 32 | 36 | 177187 | 25642399 | 16351861 | 8681165 | 603332 |
| 32 | 37 | 45 | 161 | 9327581 | 11766244 | 6642462 | 479187 |
| 64 | 29 | 37 | 875 | 9416659 | 12778323 | 7105296 | 508404 |
| 64 | 38 | 45 | 146 | 2267594 | 8910039 | 5250545 | 390798 |
| All | | | | 236519995 | 130102101 | 70140919 | 4941217 |

These disjoint intervals cover all live q below 46. Thus the new supplier has conclusion

```lean
LargePort.below (fun k q => LargePort.W k q *
  LargePort.mass (Ico 36 44) k q) ≤ 236519995
```

Use keepAll, retaining the first three older allowances 5284316, 390492639 and 9286386. Apply large_rows directly, then coreSplit and both_le. The bound on the heavy bill in µG becomes

    109 × 4002 / 4379 + (5284316 + 390492639 + 9286386 + 236519995) / 2^20
    = 711.4774434172… ≤ 713.58.

The new H3 part is 225.5630445481 µG rounded up. The remaining outer margin is 2.1025565828 µG rounded down. No savings from the middle spill or early retained caps are needed.

## Resource test

The three workload columns count the surviving groups in [the scalar and run experiments](HeavyGateEstimate2752.md) and [the block experiment](HeavyActionPacking2752.md). Use the same per-group cuts and price checker. No extra ticket calculation enters the kernel replay for the 336 omitted cells. At 52000 units/s the two-pass scalar proxy is 5004 s and the packed-run proxy 2698 s. At 19000 runs/s it is 7383 s. To meet 4000 s the runs need 35071/s including overhead, or the block variant must sustain 2471 products/s including all other work. Those rates are unmeasured.

At 1 KiB of retained reduction data per run, the largest group would consume 9.14 GiB before overhead. Split by adjacent date pairs if the measured peak is too high, then account for the repeated prefixes. The wiring estimate is 72 × 256 + 9 × 1024 = 27648 bytes before the comparison theorem. Even counting all 1539521 bytes of the shared Heavy inventory against H3 leaves over a million bytes of the proposed 2600 KiB for additional proofs. These are conditional planning figures. The nine endpoint inequalities, their Lean implementations and the clean-build gate measurements are still required.
