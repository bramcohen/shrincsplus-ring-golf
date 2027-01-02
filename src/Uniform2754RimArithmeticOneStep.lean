import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticLinearBlock
import Uniform2754RimArithmeticScaleOne
import Uniform2754RimArithmeticDefOne
import Uniform2754RimArithmeticColumn
import Uniform2754RimArithmeticScaleCenter
import Uniform2754RimArithmeticEndCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
open Pool
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
section
def earlyCenter (i : ℕ) := centerValues[i]?.getD 0
def earlyOne (i : ℕ) := oneGuardValues[i]?.getD 0
def laterZero : List ℤ := eval% (List.range 79).map (columnStep centerPacked earlyCenter)
def laterOne : List ℤ := eval% (List.range 78).map (step centerPacked costPacked massOne 56 earlyCenter earlyOne)
end

def g0 (i : ℕ) := centerValues[i]?.getD 0
def g1 (i : ℕ) := oneGuardValues[i]?.getD 0
def u (i : ℕ) := laterZero[i]?.getD 0
def v (i : ℕ) := laterOne[i]?.getD 0

theorem u_checked : (List.range 79).all
    (fun i => decide (columnStep centerPacked g0 i = u i)) = true := by decide +kernel

theorem u_eq (i : ℕ) (hi : i ≤ 78) : u i = centerStep centerGuard i := by
  have e : columnStep centerPacked g0 i = u i :=
    of_decide_eq_true (List.all_eq_true.mp u_checked i (List.mem_range.mpr (by omega)))
  exact e.symm.trans (columnStep_eq _ _ _ centerPacked_eq
    (fun j hj => (centerGuard_eq j hj).symm) i hi)

def fast (F : Matrix) := step centerPacked costPacked F

theorem fast_eq (F : Matrix) (hf : ∀ c i, c ≤ 77 → F c i = aggregate massPatterns 1 c i)
    (A : ℕ) (U V U' V' : Curve)
    (hu : ∀ i, i ≤ 78 → U i = U' i) (hv : ∀ i, i ≤ 77 → V i = V' i)
    (c : ℕ) (hc : c ≤ 77) :
    fast F A U V c =
    step (aggregate massPatterns 0) (aggregate costPatterns 0) (aggregate massPatterns 1)
      A U' V' c :=
  step_congr _ _ _ _ _ _ _ _ _ _ _ c
    (fun i => massPacked_eq c i (by omega)) (fun i => costPacked_eq c i (by omega))
    (fun i => hf c i hc) (fun i _ => hu i (by omega)) (fun i _ => hv i (by omega))

#print axioms u_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
