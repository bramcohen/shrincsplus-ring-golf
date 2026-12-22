import Uniform2754ChainFootprintSplitEightD0
import Uniform2754ChainFootprintSplitEightD1
import Uniform2754ChainFootprintSplitEightD2
import Uniform2754ChainFootprintSplitEightD3
import Uniform2754ChainFootprintSplitEightD4
import Uniform2754ChainFootprintSplitEightD5
import Uniform2754ChainFootprintSplitEightD6
import Uniform2754ChainFootprintSplitEightD7
import Uniform2754ChainFootprintSplitEightD8
/-! All terminal rates on the fourth date read o=true, for both values of
    the invoice flag. Keep every split e,l in that part of the deck. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Split.LastEight
open Sparse
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

noncomputable section

def lookup (e l : ℕ) (h : e+l ≤ 8) :
    { z : Line // Check 8 16 8 e l true z } :=
  match e, l, h with
  | 0, 0, _ => v0x0
  | 0, 1, _ => v0x1
  | 1, 0, _ => v1x0
  | 0, 2, _ => v0x2
  | 1, 1, _ => v1x1
  | 2, 0, _ => v2x0
  | 0, 3, _ => v0x3
  | 1, 2, _ => v1x2
  | 2, 1, _ => v2x1
  | 3, 0, _ => v3x0
  | 0, 4, _ => v0x4
  | 1, 3, _ => v1x3
  | 2, 2, _ => v2x2
  | 3, 1, _ => v3x1
  | 4, 0, _ => v4x0
  | 0, 5, _ => v0x5
  | 1, 4, _ => v1x4
  | 2, 3, _ => v2x3
  | 3, 2, _ => v3x2
  | 4, 1, _ => v4x1
  | 5, 0, _ => v5x0
  | 0, 6, _ => v0x6
  | 1, 5, _ => v1x5
  | 2, 4, _ => v2x4
  | 3, 3, _ => v3x3
  | 4, 2, _ => v4x2
  | 5, 1, _ => v5x1
  | 6, 0, _ => v6x0
  | 0, 7, _ => v0x7
  | 1, 6, _ => v1x6
  | 2, 5, _ => v2x5
  | 3, 4, _ => v3x4
  | 4, 3, _ => v4x3
  | 5, 2, _ => v5x2
  | 6, 1, _ => v6x1
  | 7, 0, _ => v7x0
  | 0, 8, _ => v0x8
  | 1, 7, _ => v1x7
  | 2, 6, _ => v2x6
  | 3, 5, _ => v3x5
  | 4, 4, _ => v4x4
  | 5, 3, _ => v5x3
  | 6, 2, _ => v6x2
  | 7, 1, _ => v7x1
  | 8, 0, _ => v8x0
  | 0, _+9, h => False.elim (by omega)
  | 1, _+8, h => False.elim (by omega)
  | 2, _+7, h => False.elim (by omega)
  | 3, _+6, h => False.elim (by omega)
  | 4, _+5, h => False.elim (by omega)
  | 5, _+4, h => False.elim (by omega)
  | 6, _+3, h => False.elim (by omega)
  | 7, _+2, h => False.elim (by omega)
  | 8, _+1, h => False.elim (by omega)
  | _+9, _, h => False.elim (by omega)

def deck : Deck := fun e l i o t =>
  if h : o = true ∧ e+l ≤ 8 then get (lookup e l h.2).1 i t
  else Port.physical 8 16 8 e l i o t

theorem agrees : Agrees deck 8 16 8 := by
  intro e l h i o t
  rw [deck]
  split
  · rename_i ho
    have he := ho.1
    subst o
    exact ((lookup e l h).2 i t).trans (row_eq 8 16 8 e l i true t)
  · exact Port.physical_agrees 8 16 8 e l h i o t

def X := Memo.Rim.cut deck 8 8
theorem ok : X = Ending.sliced 3 := Memo.Rim.valid agrees (le_refl 8) (by decide)

#print axioms agrees
#print axioms ok
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Split.LastEight
