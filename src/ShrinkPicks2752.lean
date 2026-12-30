import Uniform2752PairedLowFree
import Uniform2754PairedLowCarryEq

namespace Alias29.PairLite.Tape.P1.ShrinkPicks
set_option autoImplicit false

theorem uncached {B : Rates} {C : Columns} {q V : ℕ}
    (h : ∀ x : Fin 9, test B C x.val 1 = true)
    (w : wideTest q B V = true) :
    layer q B C V = Free2752.layerFree (retained C) B := by
  have hp : packed q B C V = B := by
    rw [packed, memoEq, checkLookup h, carryEq w]
  rw [layer, hp, Free2752.layerFree]
#print axioms uncached

theorem same_layer {B : Rates} {C D : Columns} {q V W : ℕ}
    (hc : ∀ x : Fin 9, test B C x.val 1 = true)
    (hw : wideTest q B V = true)
    (hd : ∀ x : Fin 9, test B D x.val 1 = true)
    (hu : wideTest q B W = true)
    (hpick : retained C = retained D) :
    layer q B C V = layer q B D W := by
  rw [uncached hc hw, uncached hd hu, hpick]
#print axioms same_layer

end Alias29.PairLite.Tape.P1.ShrinkPicks
