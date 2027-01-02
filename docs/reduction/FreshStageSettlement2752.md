# Settling an installed fresh stage at its first stop

The physical input to `hstop` splits into two facts about an ended
phase. The first-hit construction determines whether later phase
times collapse. Settlement determines the next recorded fee and
level. Keep these separate so a report endpoint can be used at the
actual stopping time of `FreshStageStops.times`.

## Quiet interval and end cases

Fix the live cut `i` at level `j` and time `a`. At a chosen phase
stop `t`, assume the earlier phases passed and no eligible ready
state occurs between `a` and `t`, excluding `t`. To prove the
second fact after `tScan`, use `Chain.stage_quiet` with the abort
test. Every actual ready state has PC `0x1238`, by `ScanAt.pc`.
An observable abort test covering that PC, a terminal result and
the fuel limit therefore covers every eligible ready state. A
passing endpoint excludes abort. The separate scan-path proof
must rule out a ready state between `a` and the post-HASH scan
boundary. To use this test on installed rows, identify its first
hit with the typed report endpoint from the same run.

At an open retry endpoint `t < L`, `Ready` for cut `i+1` at
level `j+1` identifies the next cut. The paid memory field is
`j+1`. A `Ready` at `j` would give two different natural values
for this same word. Consequently `Cuts.next_at` and the
definition of `Cuts.cutAt` pick `(t,j+1)`. The active field of
the actual ready record shows that the level is valid. Both the
next live level and the next fee follow by rewriting the segment
status and `feeAt_succ_cut` with this cut record.

For an already terminal endpoint `t ≤ L`, no later state is
open. The open-prefix exclusion and this fact extend quietness
through `L`. At a fuel-limit endpoint the same extension holds
because eligible ready times are strictly less than `L`. In both
cases `Cuts.next_after` excludes any next cut, and the fee is
`runBlocks L = runBlocks t`. The equality uses
`runBlocks_stable` in the terminal case and `t = L` in the other.

The proof can also receive a closing suffix certificate consisting
of no eligible ready state through `L` and
`runBlocks L ≤ runBlocks t + tail`. It then yields `none` at the
next cut and the exact upper bound with `tail`. A rejection can
use an already terminal endpoint after the three closing ordinary
instructions. This preserves the block charge at entry `0x136c`
by `runBlocks_eq_at_reject`, and the two intermediate PCs are
`0x1370` and `0x1374`. For success, keep the owner stop at the valid
pack call and give its closing suffix as separate evidence. A path
with an endpoint and a block bound alone does not establish the
no-ready property of its intermediate states.

## The existing hstop consumer

For each failed reached phase apply the same settlement conclusion

```lean
feeAt sub sk tree mark (i + 1) (m, g) ≤ runBlocks sub sk (m, g) t ∧
  (liveAt sub sk tree mark (i + 1) (m, g) = none ∨
    ∃ h : j.val + 1 < 15,
      liveAt sub sk tree mark (i + 1) (m, g) = some ⟨j.val + 1, h⟩)
```

Rewrite the later boundary times by `endAt_eq_after_failure`.
This makes `tOwn = t` and gives the three, two or one time
equalities in the respective consumer arguments. At owner pass
use the closing suffix with `tail ≤ 154`. The exact arithmetic
and value comparison then use `hstop_of_collapsed_times`.
The settled endpoints must come from actual lower and owner
reports. This reduction keeps the installed stage indicators,
fee bounds and joint coupling estimates at their original types.
