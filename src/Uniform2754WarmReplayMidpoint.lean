import Uniform2754WarmReplayMass
import Uniform2754RimArithmeticScaleAdaptiveAll
import Uniform2754RimArithmeticEndReducedGuard

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open _root_.Uniform2754.WarmReplayDigit Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096

def baseGuard : Moments := fun v i j => reducedGuard v i j / 1020^50

theorem baseGuard_eq (v : Cut) (i j : ℕ) (h : i+j ≤ 28) :
    baseGuard v i j = Cap.guards 28 v i j := by
  rw [baseGuard,reducedGuard_eq,Cap.guards_eq 28 v i j h (by decide)]
  exact Int.mul_ediv_cancel_left _ (by decide +kernel)

theorem guardSmall (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    inputMass (inputs baseGuard (a,b)) ≤ 2^400 := by
  have tab : (List.range 4).all (fun i => (List.range 4).all fun j =>
      decide (inputMass (inputs baseGuard (i,j)) ≤ 2^400)) = true := by
    simp only [inputMass,listSum]
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tab
  exact tab a ha b hb

theorem lateShiftSmall (d : ℕ) (hd : d < 180) :
    shiftMass (shifts 56 d) ≤ 2^195 := by
  have tab : (List.range 180).all (fun i =>
      decide (shiftMass (shifts 56 i) ≤ 2^195)) = true := by
    simp only [shiftMass,listSum]
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tab
  exact tab d hd

theorem lateNoCarry (L : Routes) (ok : validRoutes L = true) (small : cost L ≤ 2^18) (c : ℕ) :
    mass 56 baseGuard L c + 2^1279 < 2^1280 := by
  have h := (massSmall guardSmall lateShiftSmall L ok c).trans (mul_le_mul_of_nonneg_right small (by decide +kernel))
  exact lt_of_le_of_lt (add_le_add_left h _) (by decide +kernel)

open Adaptive
set_option maxHeartbeats 32000000

private theorem lateAnswer_eq (A : ℕ) (T : Moments) (L : Routes) (c h : ℕ) :
    answer A T L c h = Adaptive.run 28 A L T c h := by
  simp only [answer,Adaptive.run,Adaptive.piece_message,Adaptive.row_eq]

theorem lateValid (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    validRoutes (lateRoutes (a,b)) = true ∧ cost (lateRoutes (a,b)) ≤ 2^18 := by
  have tab : (List.range 4).all (fun i => (List.range 4).all fun j =>
      validRoutes (lateRoutes (i,j)) && decide (cost (lateRoutes (i,j)) ≤ 2^18)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at tab
  exact tab a ha b hb

def midCheck (v : Cut) (c h : ℕ) :=
  compareDigit (2^1280) (28+29*h)
    (packedSum (2^1280) 56 baseGuard (lateRoutes v) c % (2^1280)^(29*(29-c)))
    (total h * WarmGrid.midpoint v c h) (2^1279)

/-- The eight late supports suffice for every midpoint cell used by the early replay. -/
theorem middleReplay
    (checks : ∀ a b, a ≤ b → Cap.Active (a,b) → ∀ c h, c+h+loss (a,b) ≤ 28 →
      midCheck (a,b) c h = true) : needs 28 (Cap.later 28) WarmGrid.midpoint := by
  intro a b hab active c h hc
  have hch : c+h ≤ 28 := by omega
  have bounds := active
  simp only [Cap.Active,Cap.Small] at bounds
  have valid := lateValid a b (by omega) (by omega)
  have e := verify (by decide +kernel : (1:ℤ) ≤ 2^1280) 56 baseGuard (lateRoutes (a,b)) c h hch
    (WarmGrid.midpoint (a,b) c h) (2^1279) (lateNoCarry _ valid.1 valid.2 c) (checks a b hab active c h hc)
  have symm (v : Cut) (i j : ℕ) (hij : i+j ≤ 28) :
      baseGuard v.swap i j = baseGuard v i j := by
    rw [baseGuard_eq _ _ _ hij,baseGuard_eq _ _ _ hij,Cap.guards_swap 28 (by decide) v i j hij]
  rw [lateAnswer_eq,Adaptive.run,plain_eq 28 _ 56 _ _ _ (lateRoutes_ok a b hab active) symm c h hch] at e
  exact (Cap.block_congr 28 _ _ _ _ _ _ _ hch
    (fun v i j hij => (baseGuard_eq v i j (hij.trans hch)).symm)).trans e
#print axioms middleReplay
