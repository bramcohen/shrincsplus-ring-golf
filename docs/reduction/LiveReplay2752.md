# Live cut classes for skip and replay

Use the finite cut transcript kap at a fixed message. In each class split on
existence of a sample live at the specified level. Without a witness both
weighted indicators vanish pointwise. With a witness cut_hconst fixes the
level, cut_hlive identifies history length and fee, and cut_hinv gives both
directions of class membership under replacement of the scan reply.
This restricts the invariance premise to exactly the branch that invokes
fiber_skip_le or fiber_shared_le. The partition and coefficients are unchanged.

For skip, rewrite the class mark and history to their sample values and
read the scan reply by hashOf_mem at cut_hq. The trace tag then forces the
physical selector to skip. Rewrite the current fee by cut_hb and use the
existing sheet15Flow skip inequality. For replay use the same transcript,
with the sample stratum stratAt, and apply the per-stratum prefix price.

These are conditional reductions. The gaps are scan coverage, live entry and
step witnesses, the physical skip fee and next level, and shared conditional
prices and their scalar allowances. No new numerical estimates are used.
