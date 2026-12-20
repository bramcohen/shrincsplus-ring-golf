import Uniform2754CarrierMix

/-! Align the factorial denominators before adding displacements. -/
namespace Uniform2754.CarrierDerivative
open Polynomial Finset
noncomputable section

def restore (H y : ℕ) := rise y (H-y) * 256^y

theorem restore_unit (H y : ℕ) (hy : y ≤ H) :
    (restore H y : ℚ) * unitAt H y = (H.factorial : ℚ) * 256^H := by
  have fac : (rise y (H-y) : ℚ) * y.factorial = H.factorial := by
    exact_mod_cast (rise_factorial y (H-y)).trans (by rw [Nat.add_sub_of_le hy])
  have power : (256:ℚ)^y * 256^(H-y) = 256^H := by rw [← pow_add,Nat.add_sub_of_le hy]
  rw [restore,unitAt,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_mul_mul_comm,fac,power]

def readAt (H B : ℕ) (x : ℕ → ℕ) (b : ℕ) :=
  ∑ v ∈ range (b+1), restore H (b-v) * (x v / B^(H-(b-v)) % B)

theorem readAt_eq {H B b : ℕ} {F : ℕ → ℕ[X]} {f : ℕ → ℕ → ℚ}
    (hb : b ≤ H)
    (rep : ∀ v ∈ range (b+1), Enc H (F v) (f v))
    (cap : ∀ v ∈ range (b+1), (F v).eval 1 < B) :
    (readAt H B (fun v => (F v).eval B) b : ℚ) =
      (H.factorial : ℚ) * 256^H * ∑ v ∈ range (b+1), f v (b-v) := by
  rw [readAt,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hy : b-v ≤ H := by omega
  rw [Nat.cast_mul,(rep v hv).read (cap v hv) _ hy,← mul_assoc,restore_unit _ _ hy]

def total (f : ℕ → ℕ) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i) n

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

def every (p : ℕ → Bool) (n : ℕ) :=
  Nat.rec (motive := fun _ => Bool) true (fun i v => v && p i) n

theorem every_true (p : ℕ → Bool) {n : ℕ} (h : every p n = true)
    (i : ℕ) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every p n && p n) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.2
    · exact ih h.1 lt

def testRow (H B n : ℕ) (x q : ℕ → ℕ) :=
  every (fun b => decide (total (fun v =>
    restore H (b-v) * (x v / B^(H-(b-v)) % B)) (b+1) ≤ q b)) n

theorem row_valid {H B n : ℕ} {x q : ℕ → ℕ} (h : testRow H B n x q = true)
    (b : ℕ) (hb : b < n) : readAt H B x b ≤ q b := by
  have step := every_true _ h b hb
  simpa only [total_eq,readAt,decide_eq_true_eq] using step

#print axioms row_valid
#print axioms readAt_eq
end
end Uniform2754.CarrierDerivative
