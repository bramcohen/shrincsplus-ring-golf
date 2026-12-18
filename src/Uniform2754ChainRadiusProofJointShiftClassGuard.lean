import Uniform2754ChainRadiusProofJointShiftGuard28
import Uniform2754ChainRadiusProofJointShiftGuardEq
import Uniform2754ChainRadiusProofJointShiftAxes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 17000

theorem kindReady (a : Fin 6) (ha : a.val < 5) :
    PairLite.radiusCheck (widthAt a) (blockAt a) 8 = true := by
  fin_cases a
  · exact PairLite.guard28Class0
  · exact PairLite.guard28Class1
  · exact PairLite.guard28Class2
  · exact PairLite.guard28Class3
  · exact PairLite.guard28Class4
  · exact False.elim ((by decide : ¬((5:Fin 6).val<5)) ha)

theorem kindLimit (u b k e l : ℕ) (hb : b ≤ 7) (hp : k+e+l ≤ 28) (hn : e+l ≤ 8)
    (i seen out : Bool) (tag : Fin 4) :
    modeEval u b k (lanes e l) i seen out tag 1 < 2^512 := by
  have ha : (kindAt u b).val < 5 := by
    unfold kindAt
    split_ifs <;> first | decide | omega
  have c := RapidRank.chosen u b
  simp only [modeEval,natCongr c]
  exact lt_of_le_of_lt (channelModeLimit (widthAt (kindAt u b)) (blockAt (kindAt u b)) k e l i seen out tag)
    (modeLimit _ _ _ (kindReady _ ha) k e l hp hn i)

theorem gridRead (u b k e l s : ℕ) (hb : b ≤ 7) (hp : k+e+l ≤ 28)
    (hn : e+l ≤ 8) (hs : s ≤ k+e+l) (i seen out : Bool) (tag : Fin 4) :
    unpack (2^512) (unpack (2^14848)
      (modeClass e l (2^512) (2^14848) (28-e-l) i seen out tag (kindAt u b)) k) s =
      modeWord u b k (lanes e l) i seen s out tag := by
  have p (x : ℕ) (hx : x≤28-e-l) :=
    kindLimit u b x e l hb (by omega) hn i seen out tag
  have t : (2^512 : ℕ)^(28-e-l+e+l+1) ≤ 2^14848 := by
    rw [show 28-e-l+e+l+1=29 by omega,←pow_mul]
  rw [←matrixShare,modeMatrixRead _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) t p]
  exact readMode _ _ _ _ _ _ _ _ _ _ (p k (by omega)) (by simp [populationSize,lanes];omega)

#print axioms gridRead
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
