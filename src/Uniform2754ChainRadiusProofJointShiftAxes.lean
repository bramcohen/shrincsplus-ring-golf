import Uniform2754ChainRadiusProofJointShiftPackedMode
import Alias29ContactsPairGatherKind
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

variable (u b e l R T L : ℕ) (i seen out : Bool) (tag : Fin 4)
def modeClass (a : Fin 6) :=
  modeMatrix (widthAt a) (blockAt a) e l R T L i seen out tag.val

theorem matrixShare :
    modeMatrix u b e l R T L i seen out tag.val =
      modeClass e l R T L i seen out tag (kindAt u b) := by
  simp only [modeClass,modeMatrixEq,modeEval,natCongr (RapidRank.chosen u b)]

theorem readClass (k s : ℕ) (hk : k ≤ L) (hs : s ≤ k+e+l)
    (t : R^(L+e+l+1) ≤ T)
    (h : modeClass e l 1 1 L i seen out tag (kindAt u b) < R) :
    unpack R (unpack T (modeClass e l R T L i seen out tag (kindAt u b)) k) s =
      modeWord u b k (lanes e l) i seen s out tag := by
  rw [←matrixShare] at h ⊢
  exact modeMatrixWord _ _ _ _ _ _ _ _ _ _ _ _ _ hk hs t h

#print axioms readClass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
