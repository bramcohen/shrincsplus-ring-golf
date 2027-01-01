# One population path for both gate types

Retain the three exact statements in ReaderPopulation2752 at 5aa245f8f,
from the indicated theorem token up to and including the displayed result
in each case. The reference fixes all implicit arguments and hypotheses.

```lean
-- gridBounds_of_path_pop, gridBounds_of_place_pop, gridBounds_of_gates_pop
GridBounds F Tg Q z hu Us X fee η
```

Keep the first proof verbatim. Its path field follows by instantiating
installedPath2752_pop at N = Q − 6 and ε = lostMass F Tg, expanding
launchDelta. Thus population bounds for I and L suffice, with the
per-outcome Kc bound unchanged. Never deduce per-outcome bounds by
dividing a population inequality.

For placement use the following exact application. For the other gate
remove the final P in gridDestP, gridServiceP, gridIEP and coupled_gridP.

```lean
refine gridBounds_of_path_pop F Tg Q z hu Us X fee η count source pg x1
  (gridDestP Δω dω tω xω G) (gridServiceP Δω dω) tω xω Keep I L
  (gridIEP Δω dω tω xω G) P y D0 M A H0 Z Hu Kc star Jx hX
  (coupled_gridP Δω dω tω xω G pg hΔ hk) ?_ ?_ ?_ hJ d0 m0 a0 z0 j0
  eD eM eA budget hI_pop hKb hL_pop
```

The remaining three pointwise goals are precisely the final three
bullets in installedPath2752_place_pop in ReaderGridPPop2752 or
installedPath2752_gates in ReaderGrid2752 with N replaced by (Q - 6).

1. Launch the sign split with the active and fitting indices and their
   last-writer and fit witnesses. Use signSplitKG_mono with hIL.
2. Apply descentK_reader with xsA, yA, so and signal at the same triple.
3. Expand the input event. Apply cnt_four to all gate fields including
   placement. Add hD0, hM and hA to dominate the four-family union.

This factors both routes through the same population theorem without
identifying the two gate types. The literal fields count and source
pass through unchanged. Pointwise clients may supply population bounds
by hI_pop_of_blocks and hL_pop_of_blocks. GridData uses its projected
gate, with the two identifying equalities by reflexivity. Keep all
suppliers, coupling lemmas and arithmetic. Eliminate only intermediate
path entry points and their proofs on this route. Any additional
consumer requiring an old entry point must be redirected or repriced.
No change to the probability bound or μG. Count the two conflicting
files in ShellTrials2752 at most once and separately.
