import Uniform2754ChainWarmProofTraceLagHornerReadState
namespace WarmCore.Intake.Light.Lag.Horner.Choice
open Finset Polynomial
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

theorem eval_flag (x g G t : ℕ) (f : ℕ → ℕ → ℕ[X]) :
    (flagged g G t f).eval x = flagged g G t (fun a b => (f a b).eval x) := by
  rw [flagged,eval_finsetSum,flagged]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem eval_filter (x G g u b : ℕ) (f : ℕ → ℕ → ℕ → ℕ[X]) :
    (filtered G g u b f).eval x = filtered G g u b (fun z w j => (f z w j).eval x) := by
  simp [filtered,choices,eval_finsetSum]
  apply sum_congr rfl
  intro z _
  congr 1
  apply sum_congr rfl
  intro w _
  split <;> simp

theorem eval_fixed (x q k y t h b a : ℕ) (rich : Bool) (s : Point) :
    (fixed q k y t h b a rich s).eval x =
      fixedState (1+x) (1+2*x) (1+4*x) (y+2*x) (y+4*x) rich b a s.i s.F h s.g s.G t
        (q-k-s.i-s.g-s.c) (s.c-s.C) s.C := by
  simp [fixed,fixedState,fixedEarly,fixedLate,eval_flag,eval_filter,cost,old]

#print axioms eval_fixed
