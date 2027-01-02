import Uniform2752InteriorPairFastEval2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands
set_option autoImplicit false

theorem pairBoundCached (k : Fin 3) (q N D : ℕ)
    (sieveQ : List (List (List ℕ))) (coverQ : List ℕ)
    (hw : W k q = (N : ℚ) / (D : ℚ))
    (hD : 0 < D := by decide)
    (hs : sieveQ = sieveCacheFast q := rfl)
    (hc : coverQ = coverCache q := rfl)
    (hnat : N * pairYList (fastJointKernelCached sieveQ coverQ) k q ≤
      cs75 k q * (D * ((16 * 2 ^ k.val) ^ q * 2 ^ 200)) := by decide +kernel) :
    W k q * ((pairY (Dated.kernel (supplyOf jointLedgers)) k q : ℚ) /
      ((16 * 2 ^ k.val : ℚ) ^ q * 2 ^ 200)) ≤ (cs75 k q : ℚ) := by
  subst hs; subst hc
  exact pairBound_of_nat k q N D hD hw (by rw [pairY_fastJointKernelCached_eq k q]; exact hnat)

end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
