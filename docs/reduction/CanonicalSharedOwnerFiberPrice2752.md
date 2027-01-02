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

## Terminal handoff obligation for the installed fiber

`shared_owner_block_cap_of_handoff` is the existing physical hard-cap
input. For each reached sample, the still-needed handoff must provide
`Launch`, `nextReady .ht0`, a `PathWindow.nextStop .ht0` prefix, and
`BankFrom` for the *same* paid run as the scheduled shared stage. The
hash, entry, tree, mark, scan index, level, and Owner ring state must
then be identified with the stage's `runC` and `e s.val`. Applying that
theorem gives the pointwise cap required by
`SharedOwnerFiberInputs` at `width paid.p`.

The additive hard-cap constant is **1,250,000, measured by inspection
of the exact theorem statements** of `shared_owner_block_cap_of_handoff`
and `SharedOwnerFiberInputs`; this is a source constant, not a timing
measurement. The remaining Owner work is the physical handoff for each
reached sample, the ordinary successful tape and offer match for
`owner_ideal_bound`, and the exceptional-pass and failure mass bounds
on the same width fibers. The existing price theorem consumes all four
once proved; it does not supply any of them.
