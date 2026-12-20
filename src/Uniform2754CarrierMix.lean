import Uniform2754CarrierDirect
import Mathlib.Tactic.NormNum

/-! Carry the factorial scale through a rank mixture and all return
counts for a fixed slot displacement. -/
namespace Uniform2754.CarrierDerivative
open Polynomial Finset IncompleteKronecker
noncomputable section

structure Enc (H : ℕ) (P : ℕ[X]) (p : ℕ → ℚ) : Prop where
  support : ∀ y, H < y → p y = 0
  repr : ∀ y, y ≤ H → (P.coeff (H-y) : ℚ) = unitAt H y * p y

variable {H : ℕ} {P : ℕ[X]} {p : ℕ → ℚ}

theorem Enc.advance (h : Enc H P p) (n : ℕ) :
    Enc H (P * (X+1)^n) (direct (1/256) n p) :=
  ⟨outside h.support n, direct_coeff h.support h.repr n⟩

theorem Enc.linear {F : ℕ → ℕ[X]} {f : ℕ → ℕ → ℚ} (s : Finset ℕ)
    (w : ℕ → ℕ) (h : ∀ i ∈ s, Enc H (F i) (f i)) :
    Enc H (∑ i ∈ s, C (w i) * F i) (fun y => ∑ i ∈ s, (w i : ℚ) * f i y) := by
  constructor
  · intro y hy
    exact sum_eq_zero fun i hi => by rw [(h i hi).support y hy,mul_zero]
  · intro y hy
    rw [finsetSum_coeff,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [coeff_C_mul,Nat.cast_mul,(h i hi).repr y hy,mul_left_comm]

def rankPoly (a : ℕ) (w : ℕ → ℕ) (F : ℕ → ℕ[X]) :=
  ∑ i ∈ range (a+1), C (w i) * (F i * (X+1)^(a-i))

theorem rank_enc {F : ℕ → ℕ[X]} {f : ℕ → ℕ → ℚ} (a : ℕ)
    (w : ℕ → ℕ) (h : ∀ i ∈ range (a+1), Enc H (F i) (f i)) :
    Enc H (rankPoly a w F) (mix (1/256) a (fun i => w i) f) :=
  Enc.linear (range (a+1)) w fun i hi => (h i hi).advance (a-i)

theorem Enc.derive (h : Enc H P p) (l : ℕ) :
    Enc H (P * (X * C 256)^l) (diff l p) := by
  induction l with
  | zero =>
    have e : diff 0 p = p := by funext y; simp [diff,rise]
    rwa [pow_zero,mul_one,e]
  | succ l ih =>
    constructor
    · intro y hy
      rw [diff,h.support (y+(l+1)) (by omega),mul_zero]
    · intro y hy
      rw [pow_succ,← mul_assoc,← mul_assoc,coeff_mul_C,Nat.cast_mul]
      have step : diff (l+1) p y = (y+1 : ℚ) * diff l p (y+1) := by
        simp only [diff,rise,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
          show y+(l+1) = y+1+l by omega,mul_assoc]
      rw [step]
      by_cases eq : y = H
      · subst y
        rw [Nat.sub_self,coeff_mul_X_zero,Nat.cast_zero,ih.support (H+1) (by omega)]
        ring
      have lt : y < H := by omega
      have prev : ((P * (X * C 256)^l * X).coeff (H-y) : ℚ) =
          unitAt H (y+1) * diff l p (y+1) := by
        rw [show H-y = H-(y+1)+1 by omega,coeff_mul_X,ih.repr (y+1) lt]
      rw [prev,unit_step lt]
      norm_num
      ring

theorem Enc.slots (h : Enc H P p) (s : Finset ℕ) (z : ℕ → ℕ) :
    Enc H (P * ∑ l ∈ s, C (z l) * (X * C 256)^l)
      (fun y => ∑ l ∈ s, (z l : ℚ) * diff l p y) := by
  rw [mul_sum]
  simp_rw [mul_left_comm P (C _)]
  exact Enc.linear s z fun l _ => h.derive l

theorem Enc.read (h : Enc H P p) {B : ℕ} (cap : P.eval 1 < B)
    (y : ℕ) (hy : y ≤ H) :
    ((P.eval B / B^(H-y) % B : ℕ) : ℚ) = unitAt H y * p y := by
  rw [kron_decode _ _ cap,h.repr y hy]

def push (B a : ℕ) (s : Finset ℕ) (w z T : ℕ → ℕ) :=
  (∑ i ∈ range (a+1), w i * (T i * (B+1)^(a-i))) *
  ∑ l ∈ s, z l * (B*256)^l

theorem packed_slots {B a : ℕ} {F : ℕ → ℕ[X]} {f : ℕ → ℕ → ℚ}
    (s : Finset ℕ) (w z : ℕ → ℕ) (h : ∀ i ∈ range (a+1), Enc H (F i) (f i))
    (cap : push 1 a s w z (fun i => (F i).eval 1) < B) (y : ℕ) (hy : y ≤ H) :
    ((push B a s w z (fun i => (F i).eval B) / B^(H-y) % B : ℕ) : ℚ) =
      unitAt H y * ∑ l ∈ s, (z l : ℚ) *
        diff l (mix (1/256) a (fun i => w i) f) y := by
  have hh := (rank_enc a w h).slots s z
  have eq (x : ℕ) :
      (rankPoly a w F * ∑ l ∈ s, C (z l) * (X * C 256)^l).eval x =
      push x a s w z (fun i => (F i).eval x) := by
    simp only [rankPoly,push,eval_mul,eval_finsetSum,eval_C,eval_pow,eval_add,eval_X,eval_one]
  rw [← eq]
  exact hh.read (by rwa [eq]) y hy

#print axioms packed_slots
#print axioms rank_enc
#print axioms Enc.slots
#print axioms Enc.read
end
end Uniform2754.CarrierDerivative
