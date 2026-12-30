# Combining contact estimates with different fixed target words

Fix a timeline, terminal witness count n and offsets d. Put
A = initial mass times (terminal rate / 2048)^n. The sum of
averaged guard envelopes over canonical lists must be at most
preGuard times the latter power. It suffices to dominate that
sum by mix P, with P a function of the forced/free settings
of HeavyHistoryFront, and meet the following conditions.

For each used setting separately, cover P by finitely many
groups. Each group has a fixed target word vector and its own
finite terms and contact coefficients. Require the exact row
expansion and per-history column bound of HeavyHistorySum
with outside factors F_g whose sum is at most A. The group's
total is then bounded by F_g times the setting's product of
bills. The product is independent of the target words, so
summing over groups and using nonnegativity gives the bound
A times this product. The groups can distinguish target tapes,
initial sets and auxiliary choices without fixing a common
direction vector across them. A zero coefficient needs no
cover. The normal setting can be given the empty cover when
its assigned mass is zero.

Apply mix monotonicity and linearity, then pre_mix. This gives
the required budget at (n,d). Quantifying over n,d gives the
CostBound for this timeline. The initial comparison to mix P
still has to account for the averaging of the near marker.
In particular one may not use one full copy of A per route.
