# Independent audit of the full fresh signer-price proof

RL-02, from CERT.3.2.ASM. I inspected the paper at `128eee0dca`, the
cut comparison correction at `8ca0a422d5`, the installed adapter at
`402171cc93`, and the scan-domain assembly at `d2b26bf39b`.
The verdicts below concern the stated conditional claims.

## Live-fiber aggregation — SOUND

A class contributes to the fresh part at level `j` only if it
contains a table live at `some j`. Classes without such a witness
give zero on both sides of the class inequality. On live classes,
level and fee constancy make their contribution to `weight` equal
to `R^b` times class probability. Width is a single value on each
table, so the sum of the three width-masked expectations equals
the fresh expectation on the class. The supplied width estimate
and the update-invariant physical fresh probability bound can be
multiplied by the nonnegative coefficient. Sum in width using
`widthRho_sum` and `width_affine_mean`, then sum over classes.
`sheet15Flow_hinner` gives the exact bound consumed by the
certificate. No conditional-expectation division is involved.
The live-only update premise used by `fresh_live_bound` is sufficient.

## Comparing transcript classes — SOUND with seed visibility

The implication from equal cut keys to equal ordinary views uses
`cutTime_class` to give equal times with the zero default.
`cutTime_le_cutT` and `obsAt_mono` then recover the observations
up to those times from `kap_obs`. Merge them with the equal
`keyView` projections. This implication applies even on dead
tables because the two time defaults are kept distinct.

For the converse, fix the live original table. Its `cutTime`
and `cutT` agree by `Cuts.segment_status` and `Cuts.status_some`.
On each query used by that table's prefix or key tree, equality
of ordinary views forces equal replies in `D`; outside `D`
both extensions give zero. Deterministic call replay at the
original prefix length gives equal prefix observations there,
and replay on the key tree gives equal key views. `SeedSeen`
supplies equality of the seed answer using one of those same
observations or the common off-domain value. Then `cutsG_agree`
identifies the cuts through `i`, including the time of the
comparison table. It does not need liveness of the comparison
table in advance. These equalities give all four projections of
`kap`. In particular the converse applies to the updated table
on either side of `cut_hinv`. EntryGap alone does not supply
`SeedSeen`.

This proves equality of the ordinary and richer fibers at the
specified live witness. It supplies the premise missing from the
earlier observation that a bound on a coarse fiber does not by
itself restrict to a finer one. The installed proof uses
`hfresh_w_concrete` on its original transcript. No refined stage
inequalities are assumed in addition to the original ones.

## Installed and scan-domain adapters — CONDITIONAL

`price_width` uses the class comparison to obtain `cut_hq`,
`cut_hmark`, `cut_hfs` and `cut_hb` on the original width fiber.
It passes the supplied scan charge, stop law and four stage
inequalities of `AtWidth` to `hfresh_w_concrete`.
`covered_of_run` uses the execute prefix of the submission run and
the call footprint inclusion. It covers executed calls.
`scanDomain` separately adds the finite message-and-salt image,
which supplies all scan coordinates for the new domain. The trace
and all hypotheses are indexed by this enlarged domain from the
start. There is no change of domain inside a conditional estimate.

`hfresh_installed` still needs the live EntryGap, StepGap,
`SeedSeen`, and the stage data. `sign_price_on_scan_domain`
additionally consumes the setup, skip and replay inputs at that
same message trace. These declarations do not close those source
obligations. The exact proof and axiom outputs require VM
verification. This audit used source inspection only.
