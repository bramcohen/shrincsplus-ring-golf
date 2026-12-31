# A smaller H3 replay by rounding the release group upward

Use [HeavyLoadCuts](HeavyLoadCuts2752.md), including its extension constant and cutoffs. This changes the prefix supplier. It requires a new version of run_loss. The earlier pairedTicks check does not certify these numbers.

## Backward comparison

In [LatePrefixFold](../../src/Uniform2754LatePrefixFold.lean) let U be the least member of a chosen subset of {0,…,7} at least as large as its argument, with 7 included. Only at t = r.start, after the usual State.reset and before computing slot rates, replace group by U(group). Retain the discard before reset. Leave the other fields, including count, alone.

The key statement using the opens of HeavyCenterSubset is

```lean
theorem onSet_group_mono {n : ℕ} (r : Row) (hw : 12 ≤ r.lanes) (A : Finset (Cell n))
    (t : ℕ) (s : State) {g : ℕ}
    (h : s.group ≤ g) (hg : g ≤ 7) :
    onSet r A t s ≤ onSet r A t {s with group := g}
```

The lane bound makes the sequence 0,2,…,12,r.lanes nondecreasing. Our rows have at least 29 lanes.

Induct backward on the remaining steps. Terminal compatibility ignores group. For the step use set_step and pair moves by the same mask subset, anonymous survivors, mode and activation. Reset either erases both groups identically or preserves their order. Eligibility and slot sizes agree. For fresh slots of size x, write the total as

    x V + min(x, stale) (P − V),

where V is the untouched rate and P the rate selected by the original time test. P is either V or its maximum with the release floor. Nonfresh totals are constant in group. Thus every direct coefficient and every product for a pair can only increase. This applies separately to the second slot with its decremented size. Even zero coefficients may be kept as formal moves. The rank price, shift and multiplicity are unchanged. Destinations agree except for their ordered group fields. Apply induction and set_nn to compare the nonnegative products and sum.

Now in a single retained step compare the original reset with the raised reset. Use exactly the preceding move comparison with the original onSet at the next date. This proves that the raised step pays at least the original continuation. A reset occurs at phase zero, so the changed step is outside the [penultimate pooling](https://github.com/bramcohen/shrincsplus-ring-golf/blob/aa5d12e5a/docs/reduction/HeavyPenultimate2752.md). That pooling still applies with group among the fixed fields. Collection is linear in the continuation, including when two raised groups coincide.

More explicitly, for the new layer X and loss Z maintain for every set A

    value (onSet r A 0) (initial r) ≤ value (onSet r A t) X + B(t) Z.

Use the original continuation everywhere. A dropped source is charged at most B(t) times its pending weight per unit, exactly as in run_dual. The ordinary-rate upper bound on every slot is unchanged, hence the same budget propagation works. For retained sources use the step comparison and upward rounding, or the two-step column inequality with no intermediate discard. Terminal B is 2. Apply set_initial and envelope_loss as in [HeavyEarlySeed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/aa5d12e5a/src/HeavyEarlySeed2752.lean) to obtain run_loss with the new paid and loss. This avoids comparing two rounded integer layers after merging. In particular the proof never needs a ceiling of a sum to dominate the sum of ceilings.

## Reproduction and price

The mask is the sum of 2^g over allowed g below 7. Implement U after computing the original g by incrementing while g < 7 and the corresponding mask bit is unset. Use the same mask for all eight dates at one endpoint, so all shared layers remain valid. In the order below take each group of eight dates in ascending order with centers, using the optional penultimate columns. SHA256 of the concatenated raw lines returned by generate, including newlines, is `650db4ac74829eca72a27b879107fd653832ddcf1537a58c0dc63ed12b02dece`. Price by the same nine ceilings per date as in HeavyLoadCuts.

|Width|a|n|Cut|Mask|C|Charged ticks|Runs|
|---:|---:|---:|---:|---:|---:|---:|---:|
|16|29|30|128|124|19358583|77559961|5476443|
|32|29|31|128|124|5888821|67912144|5173598|
|16|31|33|129|88|2323319|34647365|4050717|
|32|32|36|128|88|182674|26345184|4102829|
|64|29|37|127|40|934|9978656|3225612|
|16|34|39|136|96|13692|13315647|3047789|
|16|40|45|141|96|93|181706|3040448|
|32|37|45|137|96|109|6268130|3055008|
|64|38|45|142|96|72|1111053|2426976|

The resulting H3 allowance is 237319846 ticks or 226.3258419037 µG rounded upward. The full bill is

    109 × 4002 / 4379 + (5284316 + 390492639 + 9286386 + 237319846) / 2^20
    = 712.2402407728… µG ≤ 713.58.

The combined replay counted 61302312 scalar emissions, 33599420 packed runs and 2370150 block opportunities. Two passes in 4000 s require 16800 runs/s inclusive of overhead. At 19000 runs/s the proxy is 3537 s, at 52000 about 1293 s rounded up. The older 4200/s end-to-end proxy would fail at 16000 s. At 1 KiB/run the largest group gives 5.23 GiB rounded up before overhead. The same 72 date checks and nine groups need four mask choices in addition to the previous wiring. No Lean resource gate has been measured.
