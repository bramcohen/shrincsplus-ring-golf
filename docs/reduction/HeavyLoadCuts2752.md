# H3 with three exclusions and revised cutoffs

This refines [HeavyNineLoads2752](HeavyNineLoads2752.md) using the same nine groups. Replace 2043 by 2045 throughout the extension lemma and the division-free comparison.

## Proof of the improved extension lemma

At j exclude the two parents of S. These cover every new GoodSend by parents, applied with the opposite direction. They also cover every way the new ticket could visit S at j+1 by the path equation with its actual direction. For a bit b witnessing failure of Immediate, the two candidates at j+1 for Pair with step S b are S itself and otherPar S b, by parents applied to each disjunct of Pair. Thus it suffices to exclude otherPar S b at j+1. All three visit bounds apply even though b may depend on the fixed old sample. The new ticket is fresh. The conditional lower bound is therefore 1−3/2048. The positive witnesses and averaging proof are unchanged.

## Endpoint contract

With the notation of RouteDigits and L.valid, prove the following implication at each listed endpoint n, using its listed cut.

```lean
(∑ t : Fin 8, pairedTicks L k n ⟨t.val+36, by omega⟩ cut) ≤ C →
  LargePort.W k n * LargePort.mass (Ico 36 44) k n ≤ (C : ℚ)
```

Distribute multiplication over the mass sum and reindex by t ↦ t+36, with inverse j ↦ j−36. Rewrite each probability by late_exact. Apply earlyTicks_bound, then paired_eq in reverse, sum the eight inequalities and cast the input bound. This uses only the per-date argument inside final_of_paired. Individual dateCap comparisons can fail with these cuts.

For reproduction, run the grouped prefix with centers on the listed triples, dates 36 through 43 inclusive. In [heavy_review.check](scripts/heavy_review.py) retain the nine integer ceilings in result before the assertion against the old table. C sums those integers over the eight dates. Charge each C by the division-free comparison with 2045. The last two columns count [packed runs](HeavyGateEstimate2752.md) and [block opportunities](HeavyActionPacking2752.md) with common prefixes shared.

| Width | a | n | Cut | C | Charge | Runs | Blocks |
|---:|---:|---:|---:|---:|---:|---:|---:|
|16|29|30|128|19357456|77555446|6746861|487005|
|16|31|33|129|2257261|33662250|7040548|505106|
|16|34|39|136|13144|12782710|6557759|474706|
|16|40|45|141|99|193429|6277849|456688|
|32|29|31|128|5893471|67965770|6427909|466770|
|32|32|36|128|177975|25667495|7192365|513987|
|32|37|45|137|110|6325636|6642462|479187|
|64|29|37|127|858|9166688|7105296|508404|
|64|38|45|142|79|1219072|5250545|390798|
|All|||||234538496|59241594|4282651|

Apply the same large_rows assembly with final allowance 234538496 ticks, exactly 223.67333984375 µG. The bill is

    109 × 4002 / 4379 + (5284316 + 390492639 + 9286386 + 234538496) / 2^20
    = 709.5877387129… µG.

This leaves over 3.99226 µG below 713.58. The scalar count is 105354673. At 52000 runs/s two passes cost about 2279 s, at 19000 about 6236 s. The 4000 s budget needs 29621 runs/s or 2142 blocks/s inclusive of overhead. The largest group at 1 KiB/run gives 6.86 GiB before overhead. Source wiring has the same dimensions as before. These are offline counts and hypothetical rates. Actual kernel time, memory and the endpoint checks still need validation.
