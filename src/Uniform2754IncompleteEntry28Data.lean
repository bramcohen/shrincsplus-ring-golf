import Uniform2754IncompleteEntryEval
import Uniform2754IncompleteTop32Data
import Uniform2754IncompleteWordSum
import Mathlib.Tactic.Eval
/-!
The tables of the collapsed cut-28 block of the Incomplete suffix at load 28 (judeallred-f1, CH40b).

The block is evaluated on the stored cut-32 vector (`IncompleteTop32Data.TP`) one slice at a time, a
slice being the states with `x` names in the latest word, `x = 0, …, 29`.

* `Vx`: the slice tables.  Entry `(i, h)` of slice `x` is a numerator over `2^200` of
  `h! · 2^(-11 h)` times `1/256` of the stored vector at `(i, x, h)`.
* `PA5`: the packed return rows of each slice and penalty group, at return fee `4 / 2^11`.
* `TP5`: the stored rows, by slice and group, indexed by the first entry degree; digit `U` in base
  `2^1280` is the numerator over `2^128` of the group's value at the second entry degree `U + x`.
* `E28`: the entry table.  Entry `(I, J)` is the sum over the slices and groups of those digits,
  a numerator over `2^120` (the factor 256 restored).

All four are computed by one `eval%` (which recomputes the cut-32 rows, the cut-28 mask tables and
the summed word table).  `Vx` and `PA5` are checked here (`pre_x`: the slice tables against the
stored vector, the packed rows against their definition), and `E28` against `TP5` (`e_ok`).  The
rows `TP5` are checked in `Uniform2754IncompleteEntry28G{0,1,2}`.
-/
namespace Uniform2754.IncompleteEntry28Data

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteLaw IncompleteWordCert IncompleteWordRows IncompleteWordRound IncompleteWordSum
  IncompleteTopEval IncompleteMaskData IncompleteEntryEval IncompleteTop32Data

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
noncomputable def All :
    List (List (List ℕ)) × List (List (List (List ℕ))) × List (List (List ℕ)) × List (List ℕ) := eval% (
  let Wr := wrGenAll spec32 (2 ^ 560) 112
    (combineAll (allBlocksA spec32 (2 ^ 560) 29 rows32 158) (allBlocksB spec32 (2 ^ 560) 29 rows32 158))
  let TP := [topGenG 8 0 5 Vs (genAll 32 3 false).2 (genAll 32 3 true).2 Wr,
   topGenG 8 6 12 Vs (genAll 32 8 false).2 (genAll 32 8 true).2 Wr,
   topGenG 8 13 29 Vs (genAll 32 15 false).2 (genAll 32 15 true).2 Wr]
  entryGen TP (genAll 28 3 false).2 (genAll 28 3 true).2 (genAll 28 8 false).2 (genAll 28 8 true).2
    (genAll 28 15 false).2 (genAll 28 15 true).2
    (wsGen spec28 (2 ^ 540) 112
      (combineAll (allBlocksA spec28 (2 ^ 540) 29 rows28 188) (allBlocksB spec28 (2 ^ 540) 29 rows28 188))))

noncomputable def Vx : List (List (List ℕ)) := All.1
noncomputable def PA5 : List (List (List (List ℕ))) := All.2.1
noncomputable def TP5 : List (List (List ℕ)) := All.2.2.1
noncomputable def E28 : List (List ℕ) := All.2.2.2

entry_pre pre IncompleteTop32Data.TP Vx PA5

set_option maxRecDepth 100000 in
theorem e_ok : eChk TP5 E28 = true := by decide +kernel

#print axioms pre_all
#print axioms e_ok

end Uniform2754.IncompleteEntry28Data
