# Aligning nonhead charges and the directional rate

Use numerator units of 1/2048. At a live date s (u·2^s > 1024)
write B for value (basic u q s). By basic_max, B/2048 is exactly
max(q/2048, q·freshRate u s). Let D be the prescribed deduction,
E the central exit allowance, N the immediate near allowance,
and b = (B − D + E + N)/2048. Since D ≤ q ≤ B, b is nonnegative.
This gives the budget inequality by equality with exitCap = (E+N)/2048.

For an ordinary head give the first root the direct and interior
parts of Frame.allowance only at offsets 10 through 19. For a guard
give it directCap + interiorCap at offsets 9 through 19. Outside
these intervals the first increment vanishes by the lag cutoff.
Together with N, this is at most directFee plus Guard.addition at a
guard, and at most directFee elsewhere. This uses allowance_eq and
Guard.table, including allowance 0 at lag nine. The direct list is
Frame.allowances. In particular the exit unit is used only once.

Expand finalBase_sum on both lists of ordinary roots. If their summed
increments in numerator units are bounded by the fast transport,
site_bill bounds the final price by

    (site / K.u + guard correction − D) / 2048.

Rounding a site up in numerator units before subtracting D also suffices
by the natural subtraction inequality. The statement is restricted to
live requests. Before the live threshold the rate vanishes, so use the
absence of a feasible request there instead of extending the identity.
