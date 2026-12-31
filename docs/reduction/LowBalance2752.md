# Low bill at the retained cap 1136

## Approach

Use the single balance in [hM1_of_balance](../../src/Uniform2752LocalFourHM1Fold.lean)
with the original [Bands bound](../../src/Uniform2752InteriorBandAssembly.lean).
This leaves the per-case Certified obligations of
[BandSchedule](BandSchedule2752.md) intact. The 75 separate pair totals
are unnecessary for this implication.

## Estimate

At F = 1136 and L = 1144 the interior allowance is 2431.5 µG,
or 2549612544 ticks. The Bands target of 2530580843 ticks leaves
19031701 ticks. The 0.123 fee stays outside F.

## Proof

Divide the interior inequality by the positive tick scale 2^20.
The total in ticks before the fee is bounded by
(1136 + 1144) · 2^20 + 2530580843 = 4921334123.
This is at most (47115/10) · 2^20 = 4940365824.
Apply the balance theorem to the ledger sheet of scale 5713/4002.
No numerical Walk, Bands or late-price certificate is asserted here.

## Lean

[LowBalance2752](../../src/LowBalance2752.lean) uses the tick
conclusion of joint_of_kernel directly. The proof only imports the
balance module, so it can be checked separately from the verifier
and rank slices.
