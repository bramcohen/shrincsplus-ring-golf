# R9 residuals at both R10 gate interfaces

At 6f695b932 the two original wrappers are valid conditional
inequalities. Their residual hypotheses need not hold for the
physical witnesses. Use [ReaderPopulationGates2752](../../src/ReaderPopulationGates2752.lean)
with installedPath2752_gates_pop for ReaderGateOff or
installedPath2752_place_pop for ReaderGateP. These are alternative
routes to the same bound. Each uses installed_population in
[Uniform2752ReaderPopulationPath](../../src/Uniform2752ReaderPopulationPath.lean).

## What changed since OpenMath §§1–2

* [ReaderMeasureProof2752](ReaderMeasureProof2752.md) §§4.1–4.4
  gives the joint measure including the retained exchange data.
  Its §2 projected replay and §5.2 M give the active menu
  variation. See [the recheck](ReaderMeasureRecheck2752.md)
  and [the final review](ReaderMeasureFinal2752.md) for the
  disposition of the last upper case.
* [ReaderR9Proof2752](ReaderR9Proof2752.md) §§2.3 and 3 cover
  the writer and verifier release. Sections 1, 4 and 5 give
  the exchange, marker replay and nonce and linked bounds.
  The corrections requested by [the recheck](ReaderR9Recheck2752.md)
  are in the current text. In particular the physical cursor runs
  from 0x710e0 to 0x70d80 and each decrement is 24 bytes.
  The uniform bound is 26. Only the capped image gets 15.
* These are reviewed paper arguments, conditional on their local
  machine and measure inputs. The wrappers below do not construct
  those inputs. They remove the need to assume either residual
  estimate on a single exterior.

## Putting the three counts on the same finite set

Write H = 2^128, f = 1/H, B = H², C = |Ω₀| and W = CB. Take
Z₀ = Ω₀ × Fin H × Fin H with the integer multiplicities of R9 §1.
The sums below count copies. The unreduced multiplicities matter
because the two projections group different copies together.
Extend I and L by false off usability. Keep the projected marker
count Kc even on unusable copies. A projection deleting a tuple
can cross the usability boundary.

1. For I use destination coordinates. For each place p separately,
   group by the retained data after deleting its tuple. The marker
   Pp is constant within each group by R9 §4. Set Kc(z) to the sum
   over p of the marker indicators at their respective projections.
   On a group of size b, the nonexceptional charge for p is bounded
   by b·119808 f times that indicator. Sum first over groups for p,
   then over p. Pay the exceptional set once on the full population,
   before the union over places. This gives

       Σ ind I ≤ W / 2^1500 + 119808 f Σ Kc.

2. For Kc retain the injection on usable copies. There,
   119808 Kc ≤ star + 119808 M. On an unusable copy at most
   26·2^40 markers remain, with nonnegative star and M. Each
   unusable exterior contributes B copies, so the excess is at
   most 119808·26·2^40·B·|{ω | ¬Us ω}|. Substitute the exterior
   count εC. This gives

       119808 Σ Kc ≤ Σ star + 119808 Σ M + 3115008·2^40 ε W.

   The normalization by ε is used here, before applying the gate
   theorem. Alternatively sum the old deterministic hKb over ω
   and replace the sum of indicators by the same exterior count.

3. For L use pre-exchange coordinates. Group by everything except
   the suffix tape and recompute the exchange for each tape. A
   group of size b contributes at most b·6Nf² by R9 §5.3.
   Summing the groups gives Σ ind L ≤ W·6Nf². Pulling the totals
   back through the multiplicity-preserving exchange identifies
   the very same W copies used above. No joint refinement of the
   two groupings is needed. Fixing dω before this step would
   remove the variation that gives the estimate.

These are grid_risk, grid_slots and grid_links in
[Uniform2752ReaderPopulationGrid](../../src/Uniform2752ReaderPopulationGrid.lean).
Specialize both finite pair types to Fin H and simplify with
Fintype.card_fin and Nat.cast_pow. Use the same places function
for Kc in the first two results.

## Gate proof

For a fixed usable ω use coupled_grid or coupled_gridP. The sign
split follows from signSplitKG_launch and signSplitKG_mono using
hIL. Use descentK_reader for the verifier and cnt_four with the
three event bounds for the input indicator. This finishes the
usable-subtype premises before touching any residual estimate.

Now pass the three displayed totals directly to installed_population.
Multiplying the second by f and substituting in the first leaves
f Σ star + 119808 f Σ M plus W times launchDelta ε. The first
term is already in the fee budget. The second joins the existing
middle term via gamma_absorb. The linked contribution remains
W·6Nf². Thus the switch adds no charge and leaves the unusable
copy count B·|{ω | ¬Us ω}| in the conclusion unchanged.
