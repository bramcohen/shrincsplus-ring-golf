import Uniform2754IncompleteForestPolynomial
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

theorem series_coeff (g : ℤ) (h : ℕ) (gap : ℤ) (w : Spot → ℕ) (D : ℚ) (hd : 0 < D)
    (c : ℕ) (l y : ℤ) (need : Bool) (r : ℕ) :
    ((series g h gap w c l y need).coeff r : ℚ) =
      replay g h gap (fun i => (w i : ℚ) / D) c l y need r * D^r := by
  induction c generalizing l y need r with
  | zero =>
    rw [series,replay]
    by_cases e : g*size h ≤ y+gap ∧ need = false
    · cases r <;> simp [e.1,e.2,Polynomial.coeff_one]
    simp only [if_neg e,coeff_zero,Nat.cast_zero]
    split
    · simp_all
    · simp
  | succ c ih =>
    rw [series,replay,finsetSum_coeff,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_add,mul_one,←mul_assoc,coeff_add]
    cases r with
    | zero => simp [liftMark,ih]
    | succ r =>
      rw [coeff_mul_X,coeff_mul_C,Nat.cast_add,Nat.cast_mul,ih,ih,liftMark,pow_succ]
      field_simp

theorem extractPacked (g : ℤ) (h : ℕ) (gap : ℤ) (w : Spot → ℕ) (D : ℚ) (hd : 0 < D)
    (x c : ℕ) (l y : ℤ) (need : Bool) (room : packed g h gap w 1 c l y need < x)
    (r : ℕ) :
    replay g h gap (fun i => (w i : ℚ) / D) c l y need r =
      ((packed g h gap w x c l y need / x^r % x : ℕ) : ℚ) / D^r := by
  rw [packed_coeff _ _ _ _ _ _ _ _ _ room,series_coeff _ _ _ _ D hd,
    mul_div_cancel_right₀ _ (by positivity)]

#print axioms extractPacked
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
