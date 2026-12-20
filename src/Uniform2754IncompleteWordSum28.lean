import Uniform2754IncompleteWordSum
import Uniform2754IncompleteWordRows
import Uniform2754IncompleteWords28
import Mathlib.Tactic.Eval
/-!
The summed word table of the cut-28 law, rounded to 112 fractional bits (judeallred-f1, CH40b).

`Ws` holds, by good flag, number `a` of names of the word, failure mask and survivor count, an
integer below `2^118` that over `2^112` is at least the word table of `spec28` summed over the
incoming centers with weights `1/k!` (`IncompleteWordSum.wsNum` of `IncompleteWords28.W` over
`den spec28 0 a`).  `ws_all` collects the sixty kernel checks.

`Ws` is computed by `eval%`; it is used only through the kernel-checked declarations of this file.
-/
namespace Uniform2754.IncompleteWordSum28

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

open IncompleteLaw IncompleteWordCert IncompleteWordRows IncompleteWordSum

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
noncomputable def Ws : List (List (List (List ℕ))) :=
  eval% wsGen spec28 (2 ^ 540) 112
    (combineAll (allBlocksA spec28 (2 ^ 540) 29 rows28 188) (allBlocksB spec28 (2 ^ 540) 29 rows28 188))

word_sum ws spec28 (2 ^ 540) 112 118 IncompleteWords28.W Ws

#print axioms ws_all

end Uniform2754.IncompleteWordSum28
