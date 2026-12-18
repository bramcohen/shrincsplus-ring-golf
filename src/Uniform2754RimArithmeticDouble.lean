import Uniform2754RimArithmeticDoubleStep
import Uniform2754RimArithmeticDefDouble
import Uniform2754RimArithmeticEndSecond
import Uniform2754RimArithmeticScaleStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
open Pool
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000

def g2 (i : ℕ) := twoGuardValues[i]?.getD 0
def gs (i : ℕ) := sideGuardValues[i]?.getD 0
def w (i : ℕ) := laterTwo[i]?.getD 0
def second (A : ℕ) (U V W S : Curve) :=
  twoStep centerPacked massOne massDouble costOne lastPacked A U V W S S

theorem second_eq {hs : List ℕ} (red : quadReduces hs)
    (A : ℕ) (T : Moments) (Z : Curve) (hz : ∀ z i, T z i 0 = Z i)
    (U V W S : Curve)
    (hu : ∀ i, i ≤ 78 → U i = Z i) (hv : ∀ i, i ≤ 77 → V i = T (0,0) i 1)
    (hw : ∀ i, i ≤ 76 → W i = T (0,0) i 2)
    (hl : ∀ i, i ≤ 77 → S i = T (0,1) i 1) (hr : ∀ i, i ≤ 77 → S i = T (1,0) i 1)
    (c : ℕ) (hc : c ≤ 76) :
    second A U V W S c = block hs A T (0,0) c 2 := by
  have e : CutMoment lastPacked c := fun i g => firstPacked_eq c i (by omega) g
  rw [block_two red lastPacked A Z T hz c e]
  unfold second
  apply two_congr
  · exact fun i => massPacked_eq c i (by omega)
  · exact fun i => massOne_pool c i (by omega)
  · exact fun i => massDouble_pool c i hc
  · exact fun i => costOne_eq c i (by omega)
  · exact fun i _ => hu i (by omega)
  · exact fun i _ => hv i (by omega)
  · exact fun i _ => hw i (by omega)
  · exact fun i _ => hl i (by omega)
  · exact fun i _ => hr i (by omega)

theorem w_checked : (List.range 77).all
    (fun c => decide (second 56 g0 g1 g2 gs c = w c)) = true := by decide +kernel

theorem w_eq (i : ℕ) (hi : i ≤ 76) : w i = later (0,0) i 2 := by
  have e : second 56 g0 g1 g2 gs i = w i :=
    of_decide_eq_true (List.all_eq_true.mp w_checked i (List.mem_range.mpr (by omega)))
  exact e.symm.trans (second_eq (hs:=[5,4,3,2]) quadFront_late 56 guards centerGuard guards_center
    g0 g1 g2 gs (fun j h => (centerGuard_eq j h).symm) (fun j h => (oneGuard_eq j h).symm)
    (fun j h => (twoGuard_eq j h).symm) (fun j h => (leftGuard_eq j h).symm)
    (fun j h => (rightGuard_eq j h).symm) i hi)

#print axioms w_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
