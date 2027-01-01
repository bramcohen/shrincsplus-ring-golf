# Paying a guard tuple with target-dependent groups

For one timeline, direction tag, guard tuple and terminal rate, separate
the core tape function on Unit ⊕ Fin q into the target core x and
the helper tape function by restriction. Its inverse is Sum.elim.
The uniform average becomes nested uniform averages. Keep the
canonical list sum inside the target average. Call this inner bill
B(x), which includes the helper, strip, residual and head averages.

At x, allow separate group covers of the normal contribution and
the two contributions at each (block,turn). In each cover, use as
the outside cap the conditional coefficient from HeavyTargetMix
times initial mass times the prescribed offset power. Require the
sum of these covered contributions to dominate B(x). This is an
additive split. In particular an inactive alternative can use zero
terms with zero cap. No normalization by a conditional coefficient
is required. Labels and groupings can depend on x. The cover on
an alternative must include all its routes together.

By groups_le each contribution is bounded by its cap times the
product of bills at its own setting. Sum the inequalities and
reassociate the scalar multipliers. This gives the conditional
linear combination with the table of total products multiplied
by initial mass and the offset power. Now this table is independent
of x. Apply target_avg, mix_scale and pre_mix. The result is exactly
the required bound for this tuple, including n=0. Quantify over
tuples, dates and physical paths as in middle_of_envelopes. This
leaves the physical covers at fixed x and the numerical bill.
