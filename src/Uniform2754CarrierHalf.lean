import Uniform2754CarrierMix

/-! The later blocks use rate 1/512. One extra bit per reversed
degree lets the same 1/256 evaluator handle these blocks. -/
namespace Uniform2754.CarrierDerivative
open Polynomial Finset
noncomputable section

def liftRow (H : ℕ) (p : ℕ → ℚ) (y : ℕ) := (2:ℚ)^(H-y) * p y

variable {H : ℕ} {p : ℕ → ℚ}

theorem diff_lift (hp : ∀ y, H < y → p y = 0) (l y : ℕ) :
    (2:ℚ)^l * diff l (liftRow H p) y = liftRow H (diff l p) y := by
  by_cases h : y+l ≤ H
  · have e : (2:ℚ)^l * 2^(H-(y+l)) = 2^(H-y) := by
      rw [← pow_add,show l+(H-(y+l)) = H-y by omega]
    unfold liftRow diff
    rw [← e]
    ring
  · simp only [liftRow,diff,hp (y+l) (by omega),mul_zero]

theorem direct_lift (hp : ∀ y, H < y → p y = 0) (n y : ℕ) :
    direct (1/256) n (liftRow H p) y = liftRow H (direct (1/512) n p) y := by
  conv => rhs; rw [liftRow,direct,mul_sum]
  rw [direct]
  refine sum_congr rfl fun r _ => ?_
  have eq := diff_lift hp r y
  conv at eq => rhs; rw [liftRow]
  rw [show (1/256:ℚ) = 1/512*2 by norm_num,mul_pow]
  calc
    _ = (n.choose r : ℚ) * (1/512)^r * (2^r * diff r (liftRow H p) y) := by ring
    _ = _ := by rw [eq]; ring

theorem mix_lift {p : ℕ → ℕ → ℚ} (a : ℕ) (w : ℕ → ℚ)
    (hp : ∀ i ∈ range (a+1), ∀ y, H < y → p i y = 0) :
    mix (1/256) a w (fun i => liftRow H (p i)) = liftRow H (mix (1/512) a w p) := by
  funext y
  conv => rhs; rw [liftRow,mix,mul_sum]
  rw [mix]
  refine sum_congr rfl fun i hi => ?_
  rw [direct_lift (hp i hi),liftRow,mul_left_comm]

theorem later_slots {F : ℕ → ℕ[X]} {p : ℕ → ℕ → ℚ} (a : ℕ)
    (w z : ℕ → ℕ) (s : Finset ℕ)
    (hp : ∀ i ∈ range (a+1), ∀ y, H < y → p i y = 0)
    (h : ∀ i ∈ range (a+1), Enc H (F i) (liftRow H (p i))) :
    Enc H (rankPoly a w F * ∑ l ∈ s, C (z l * 2^l) * (X * C 256)^l)
      (liftRow H (fun y => ∑ l ∈ s, (z l : ℚ) *
        diff l (mix (1/512) a (fun i => w i) p) y)) := by
  have enc := rank_enc a w h
  rw [mix_lift _ _ hp] at enc
  have support : ∀ y, H < y → mix (1/512) a (fun i => w i) p y = 0 := by
    intro y hy
    simpa [liftRow,Nat.sub_eq_zero_of_le hy.le] using enc.support y hy
  have eq : (fun y => ∑ l ∈ s, ((z l * 2^l : ℕ) : ℚ) *
      diff l (liftRow H (mix (1/512) a (fun i => w i) p)) y) =
      liftRow H (fun y => ∑ l ∈ s, (z l : ℚ) *
        diff l (mix (1/512) a (fun i => w i) p) y) := by
    funext y
    conv => rhs; rw [liftRow,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,diff_lift support,liftRow,mul_left_comm]
  rw [← eq]
  exact enc.slots s (fun l => z l * 2^l)

#print axioms later_slots
end
end Uniform2754.CarrierDerivative
