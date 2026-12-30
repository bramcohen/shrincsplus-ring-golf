import Uniform2752ReaderWordLaw

/-! Convert the conditional laws of a hidden word or a fresh field
evaluation into a low or upper step estimate. The choice of test is
fixed only within a single group and may vary from step to step. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Uniform2754.Menu Outer.Joint.ExtMeter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000

abbrev FieldValue := Fin (131 * 2^121 - 33)

variable {W : Type}

theorem start_count (s : Finset W) (event : W → Prop)
    (obs : W → FieldValue) (law : UniformOn s obs)
    (y : FieldValue) (cover : ∀ w ∈ s, event w → obs w = y) :
    ((s.filter event).card : ℚ) ≤ s.card * rateP0 := by
  have size : s.filter event ⊆ s.filter (fun w => obs w = y) := by
    intro w hw
    obtain ⟨mem,h⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem,cover w mem h⟩
  have eq : 1 / (Fintype.card FieldValue : ℚ) = rateP0 := by
    rw [Fintype.card_fin]
    decide +kernel
  have h := law y
  rw [eq] at h
  exact (Nat.cast_le.mpr (card_le_card size)).trans h

inductive InputLaw (s : Finset W) (event : W → Prop) : ℚ → Prop where
  | idle (off : ∀ w ∈ s, ¬ event w) : InputLaw s event 0
  | word (t : WordTest) (obs : W → Answer) (law : UniformOn s obs)
      (cover : ∀ w ∈ s, event w → t.matchesAt (obs w)) : InputLaw s event t.price
  | start (y : FieldValue) (obs : W → FieldValue) (law : UniformOn s obs)
      (cover : ∀ w ∈ s, event w → obs w = y) : InputLaw s event rateP0

theorem input_count (s : Finset W) (event : W → Prop) (price : ℚ)
    (law : InputLaw s event price) :
    ((s.filter event).card : ℚ) ≤ s.card * price := by
  cases law with
  | idle off =>
    have h : s.filter event = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
      exact off w (mem_filter.mp hw).1 (mem_filter.mp hw).2
    simp [h]
  | word t obs h c => exact word_count s event t obs h c
  | start y obs h c => exact start_count s event obs h y c

variable [Fintype W] {n : ℕ} (live : W → Prop) (b : W → Fin n → Bid) (hit : W → ℕ → Prop)

theorem input_steps (part : Bid → Prop) (rate : Bid → ℚ)
    {T : Fin n → Type} [∀ i, Fintype (T i)]
    (group : ∀ i, W → T i) (price : ∀ i, T i → ℚ)
    (funds : ∀ i w, price i (group i w) ≤ if live w then rate (b w i) else 0)
    (law : ∀ i t, InputLaw (univ.filter (fun w => group i w = t))
      (occurs live b hit part i) (price i t)) :
    StepBound live b hit part rate :=
  grouped_steps live b hit part rate group price funds fun i t =>
    input_count _ _ _ (law i t)

end
end Uniform2754.Compiler.Tape.ReaderService.Account
