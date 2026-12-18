import Uniform2754RimArithmeticScaleAdaptiveEarly
import Uniform2754RimArithmeticScaleAdaptiveSupport500
import Uniform2754RimArithmeticScaleAdaptiveSupport501
import Uniform2754RimArithmeticScaleAdaptiveSupport502
import Uniform2754RimArithmeticScaleAdaptiveSupport503
import Uniform2754RimArithmeticScaleAdaptiveSupport511
import Uniform2754RimArithmeticScaleAdaptiveSupport512
import Uniform2754RimArithmeticScaleAdaptiveSupport513
import Uniform2754RimArithmeticScaleAdaptiveSupport523

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

def lateRoutes : Cut → Support
  | (0,0) => Support500.routes
  | (0,1) => Support501.routes
  | (0,2) => Support502.routes
  | (0,3) => Support503.routes
  | (1,1) => Support511.routes
  | (1,2) => Support512.routes
  | (1,3) => Support513.routes
  | (2,3) => Support523.routes
  | _ => []

theorem lateRoutes_ok (a b : ℕ) (hab : a ≤ b) (h : Cap.Active (a,b)) :
    Covers [5,4,3,2] (a,b) (lateRoutes (a,b)) := by
  have cases' : a=0 ∧ b=0 ∨ a=0 ∧ b=1 ∨ a=0 ∧ b=2 ∨ a=0 ∧ b=3 ∨
      a=1 ∧ b=1 ∨ a=1 ∧ b=2 ∨ a=1 ∧ b=3 ∨ a=2 ∧ b=3 := by
    simp only [Cap.Active,Cap.Small] at h
    omega
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Support500.routes_ok
  · exact Support501.routes_ok
  · exact Support502.routes_ok
  · exact Support503.routes_ok
  · exact Support511.routes_ok
  · exact Support512.routes_ok
  · exact Support513.routes_ok
  · exact Support523.routes_ok

def laterFromRoutes (n : ℕ) : Moments := fun v i j => run n 56 (lateRoutes v) (Cap.guards n) i j

theorem laterFromRoutes_ok (n : ℕ) (hn : n ≤ 78) : needs n (Cap.later n) (laterFromRoutes n) := by
  intro a b hab active i j hij
  exact (plain_eq n [5,4,3,2] 56 (Cap.guards n) (a,b) _
    (lateRoutes_ok a b hab active) (Cap.guards_swap n hn) i j (by omega)).symm

theorem transfer_all (n c h : ℕ) (hc : c+h ≤ n) (hn : n ≤ 78) :
    transfer c h = (run n 179 earlyRoutes (laterFromRoutes n) c h : ℚ) / Cap.denominator n h :=
  early_transfer n hn _ (laterFromRoutes_ok n hn) c h hc

#print axioms transfer_all
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
