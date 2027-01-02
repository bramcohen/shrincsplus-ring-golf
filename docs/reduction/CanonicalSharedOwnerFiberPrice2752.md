# Combine Owner fiber prices across actual widths

Let (E) be an observation fiber at the reached Owner stage,
(P) its pass event and (C) its physical block charge. The
selected width (w) is allowed to depend on the sample. Partition
(E) by that width, and write (E_w) for the resulting event.

At each (E_w), assume the ordinary pass moment is bounded by
the width factor (z_w) times the installed ideal multiplier
and the mass of (E_w). The existing Owner tape coupling and
`owner_ideal_bound` give that form once the native ordinary
charge and offers have been matched. Independently require the
hard pointwise charge
(operatorname{widthBlocks}(w)+1{,}250{,}000)
and the installed mass bounds for an exceptional pass and a
failure. These are obligations on the same reached event.

Apply `stage_succ_fail_split` with terminal values (1,0) to
obtain the pass coefficient. Apply it with (0,1) to obtain
the failure coefficient. The hard exponential bound is
`owner_hard_pow_le`. Factoring out (z_w) now gives exactly
`ownerCoeffA0Q` and `ownerCoeffF0Q`, respectively.

Both coefficients are nonnegative. Raise (z_w) to
`sharedWidthCap` on each width fiber, and sum the disjoint
partition of (E). The two resulting multipliers are exactly
`sharedBackA s s.val` and `sharedBackF s s.val`. This argument
does not require the width to be fixed on the entire reached
observation, and works even if some of its width fibers are
empty.

This handles the reduction from local Owner inputs to the two
canonical stage prices. The ordinary matched tape, the pointwise
hard charge and both exceptional mass bounds are still required
on the physical Owner fibers.
