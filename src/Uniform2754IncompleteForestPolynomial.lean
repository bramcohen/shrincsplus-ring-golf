import Uniform2754IncompleteKronecker
import Uniform2754IncompletePrefixReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest

open Polynomial
open _root_.Uniform2754.IncompleteKronecker

variable (g : ℤ) (h : ℕ) (gap : ℤ) (w : Spot → ℕ)

def series : ℕ → ℤ → ℤ → Bool → ℕ[X]
  | 0, _, y, need => if g*size h ≤ y+gap ∧ need = false then 1 else 0
  | c+1, l, y, need =>
    ∑ z ∈ moves g h gap l y,
      series c (y+gap) ((arcs g h).right z) (need && decide (z.1+1 ≠ h)) *
        (1 + Polynomial.C (w z) * Polynomial.X)

def packed (x : ℕ) : ℕ → ℤ → ℤ → Bool → ℕ
  | 0, _, y, need => if g*size h ≤ y+gap ∧ need = false then 1 else 0
  | c+1, l, y, need =>
    ∑ z ∈ moves g h gap l y,
      packed x c (y+gap) ((arcs g h).right z) (need && decide (z.1+1 ≠ h)) *
        (1 + w z * x)

theorem series_eval (x c : ℕ) (l y : ℤ) (need : Bool) :
    (series g h gap w c l y need).eval x = packed g h gap w x c l y need := by
  induction c generalizing l y need with
  | zero => rw [series,packed]; split <;> simp
  | succ c ih =>
    simp only [series,packed,eval_finsetSum,eval_mul,eval_add,eval_C,eval_one,eval_X,ih]

theorem packed_coeff (x c : ℕ) (l y : ℤ) (need : Bool)
    (room : packed g h gap w 1 c l y need < x) (r : ℕ) :
    packed g h gap w x c l y need / x^r % x = (series g h gap w c l y need).coeff r := by
  rw [←series_eval] at room ⊢
  exact kron_coeff x _ (fun j => lt_of_le_of_lt (coeff_le_eval_one _ j) room) r

#print axioms packed_coeff
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
