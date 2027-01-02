# Price one reached shared HT cylinder

Fix the installed shared schedule and a stage `n < s.val`. Let
`E` be the reached event intersected with one stage observation.
Write `pass` and `fail` for the two endpoint predicates of the
schedule, and let `cost` be the block increase from `e n` to
`e (n+1)`. The following reduces the two required weighted
inequalities to physical request and defect witnesses.

If `E` is empty, all three indicators have expectation zero.
Otherwise take a table in `E`. By `shared_stage_cylinder`, the
entire event `E` is the one cylinder `Cyl S v) obtained from
this table. In `ht0_hcouple_concrete` or
`ht1_hcouple_concrete`, use the singleton type `PUnit` as the
partition index, with constant `S_pre = S` and `v_pre = v`.
The exact-cylinder equality is the partition hypothesis.
Disjointness holds because any two indices in `PUnit` agree.
The carry, number of draw steps and request map come from the
chosen physical stage opening. No probability factor is
introduced by this choice of index.

For HT0 use the screened offer tape with 898,520 entries and
the fixed charge 570,411. For HT1 the entries and fixed charge
are 1,090,041 and 917,683. The remaining successful ordinary
cost premise is precisely the corresponding ordinal-coupling
inequality: cost of the actual stage is bounded by the fixed
charge, the screened first-hit index and the `WShape` cost of
the sampled tree. The one-cylinder theorem gives the
ordinary weighted bound with the residue density
`htResidueDensity`. The corresponding
`ht0_salt_step_density_bound` or `ht1_salt_step_density_bound`
at that same tape length absorbs the density and gives the
sheet coefficient `ordinaryPrice k * multiplier k / 10^10`.

The hard power bound on `E` now follows from
`shared_ht_block_cap` and `shared_ht_hard_price`. At every
reached endpoint `StopC` holds: a candidate always exists
at the maximum of the current stage start and `CYCLE_LIMIT`.
By definition, `PassC` and `FailC` are disjoint and together
exhaust `StopC`. On `E` the fail indicator is therefore the
complement of the pass indicator.

Apply `shared_stage_pass_fail` with the ordinary price and the
hard cap above. The bad-success mass allowance is
`stageBadQ k` in both stages. The failure mass allowance is
`stageFailQ 1` for HT0 and `stageBadQ 2 + stageVetoQ 2` for
HT1. With these two conditional mass premises, the resulting
coefficients are exactly `stageA k` and `stageF k`, hence the
canonical `sharedBackA s n` and `sharedBackF s n` for this HT
stage. The remaining work is the physical ordinal request and
cost witness and the two defect masses on the actual reached
cylinder.
