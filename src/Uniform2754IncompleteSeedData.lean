import Uniform2754IncompleteSeedForm
import Mathlib.Tactic.Eval
/-!
The tables of the seed of the Incomplete suffix fold (judeallred-f1, CH40b).

The stages of `IncompleteSeedForm`, computed by one `eval%`:

* `LW`: the words of the cut-32 law with their weights.
* `CT`: the weight below each of the 6561 thresholds, in 81 chunks.
* `AT`: the atoms of the sixteen masks.
* `PT`: the survivor polynomials `P[k,h,z]` evaluated at `2^600`.
* `QT`: `P` against the fees.
* `PY`, `PY1`, `QY`, `QY1`: the window polynomials of `P` and `Q` at `2^1280` and at 1.
* `AYT`: `accum[m]` at `(k, h)` evaluated at `2^1280`.

Nothing is proved here.  The tables are used only through the kernel checks of
`IncompleteSeedC1` to `IncompleteSeedC5`.
-/
namespace Uniform2754.IncompleteSeedData

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteSeedForm IncompleteLaw

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
noncomputable def All : (List (Word × ℕ) × List (List ℕ) × List (List Atom) × List (List (List ℕ))
    × List (List (List (List ℕ)))) × List (List (List ℕ)) × List (List (List ℕ)) × List (List (List ℕ))
    × List (List (List ℕ)) × List (List (List ℕ)) := eval% seedGen

noncomputable def LW : List (Word × ℕ) := All.1.1
noncomputable def CT : List (List ℕ) := All.1.2.1
noncomputable def AT : List (List Atom) := All.1.2.2.1
noncomputable def PT : List (List (List ℕ)) := All.1.2.2.2.1
noncomputable def QT : List (List (List (List ℕ))) := All.1.2.2.2.2
noncomputable def PY : List (List (List ℕ)) := All.2.1
noncomputable def PY1 : List (List (List ℕ)) := All.2.2.1
noncomputable def QY : List (List (List ℕ)) := All.2.2.2.1
noncomputable def QY1 : List (List (List ℕ)) := All.2.2.2.2.1
noncomputable def AYT : List (List (List ℕ)) := All.2.2.2.2.2

end Uniform2754.IncompleteSeedData
