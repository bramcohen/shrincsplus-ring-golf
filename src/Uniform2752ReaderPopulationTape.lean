import Uniform2752PlayerPathReal

/-! A finite resampling argument for PlayerResidual2752 §5. Sum the
indicators of the first read of one specified successor address. A
previous event may be included in the gate at each eligible time. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2000

variable {A : Type} {n : ℕ}

def trade (i : Fin n) (x : (Fin n → A) × A) :=
  (Function.update x.1 i x.2, x.1 i)

theorem trade_twice (i : Fin n) : Function.Involutive (trade (A := A) i) := by
  rintro ⟨t,a⟩
  simp [trade]

variable [Fintype A] [Nonempty A]

theorem resample (i : Fin n) (hit : (Fin n → A) → Prop)
    (pay : (Fin n → A) → ℚ)
    (price : ∀ t, (∑ a, ind (hit (Function.update t i a))) ≤ Fintype.card A * pay t) :
    (∑ t, ind (hit t)) ≤ ∑ t, pay t := by
  let e : ((Fin n → A) × A) ≃ ((Fin n → A) × A) :=
    ⟨trade i, trade i, trade_twice i, trade_twice i⟩
  have eq := Equiv.sum_comp e (fun x => ind (hit x.1))
  simp only [Fintype.sum_prod_type] at eq
  change (∑ t, ∑ a, ind (hit (Function.update t i a))) =
    (∑ t, ∑ _ : A, ind (hit t)) at eq
  have h := sum_le_sum (s := univ) fun t _ => price t
  rw [eq] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr Fintype.card_pos)

theorem first_read (gate hit : Fin n → (Fin n → A) → Prop)
    (prior event : (Fin n → A) → Prop) (rate : ℚ) (nn : 0 ≤ rate)
    (cover : ∀ t, event t → ∃ i, hit i t)
    (once : ∀ t i j, gate i t → gate j t → i = j)
    (earlier : ∀ t i, gate i t → prior t)
    (price : ∀ i t, (∑ a, ind (hit i (Function.update t i a))) ≤
      Fintype.card A * (rate * ind (gate i t))) :
    (∑ t, ind (event t)) ≤ rate * ∑ t, ind (prior t) := by
  have pw (t : Fin n → A) : ind (event t) ≤ ∑ i, ind (hit i t) := by
    by_cases e : event t
    · obtain ⟨i,h⟩ := cover t e
      refine le_trans ?_ (single_le_sum (f := fun i => ind (hit i t))
        (fun i _ => ind_nn _) (mem_univ i))
      simp [ind,e,h]
    · rw [show ind (event t) = 0 by simp [ind,e]]
      exact sum_nonneg fun _ _ => ind_nn _
  have one (t : Fin n → A) : (∑ i, ind (gate i t)) ≤ ind (prior t) := by
    by_cases h : ∃ i, gate i t
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp [ind,hi,earlier t i hi]
      · intro j _ ne
        exact if_neg (fun hj => ne (once t j i hj hi))
    · have zero (i : Fin n) : ind (gate i t) = 0 := if_neg fun e => h ⟨i,e⟩
      simp only [zero, sum_const_zero]
      exact ind_nn _
  refine (sum_le_sum (s := univ) (fun t _ => pw t)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun i _ =>
    resample i (hit i) (fun t => rate * ind (gate i t)) (price i))).trans ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun t _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (one t) nn

omit [Nonempty A] in
theorem finite_target (gate hit : Fin n → (Fin n → A) → Prop)
    (target : Fin n → (Fin n → A) → Finset A) (rate : ℚ)
    (contains : ∀ i t a, hit i (Function.update t i a) → gate i t ∧ a ∈ target i t)
    (size : ∀ i t, gate i t → ((target i t).card : ℚ) ≤ Fintype.card A * rate)
    (i : Fin n) (t : Fin n → A) :
    (∑ a, ind (hit i (Function.update t i a))) ≤ Fintype.card A * (rate * ind (gate i t)) := by
  by_cases g : gate i t
  · rw [show ind (gate i t) = 1 by simp [ind,g], mul_one]
    refine le_trans ?_ (size i t g)
    unfold ind
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card fun a ha => (contains i t a (mem_filter.mp ha).2).2)
  · have zero (a : A) : ind (hit i (Function.update t i a)) = 0 :=
      if_neg fun e => g (contains i t a e).1
    simp only [zero, sum_const_zero, show ind (gate i t) = 0 by simp [ind,g], mul_zero, le_refl]

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
