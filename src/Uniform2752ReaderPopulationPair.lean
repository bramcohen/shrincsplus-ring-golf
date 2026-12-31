import Uniform2752ReaderPopulationTape
import Uniform2752ReaderPopulationLinks

/-! A full-word link and a terminal test cost the product of their rates
in either chronological order. The second read may depend on the first. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
open Finset
open Short2755.Windows (floorQ)
open Uniform2754.Menu (Answer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000

abbrev Words (n : ℕ) := Fin n → Answer

variable {n : ℕ}

def ReadAfter (prior event : Words n → Prop) (rate : ℚ) : Prop :=
  ∃ (gate hit : Fin n → Words n → Prop) (target : Fin n → Words n → Finset Answer),
    (∀ t, event t → ∃ i, hit i t) ∧
    (∀ t i j, gate i t → gate j t → i = j) ∧
    (∀ t i, gate i t → prior t) ∧
    (∀ i t a, hit i (Function.update t i a) → gate i t ∧ a ∈ target i t) ∧
    (∀ i t, gate i t → ((target i t).card : ℚ) ≤ 2^256 * rate)

theorem ReadAfter.bound {prior event : Words n → Prop} {rate : ℚ}
    (h : ReadAfter prior event rate) (nn : 0 ≤ rate) :
    (∑ t, ind (event t)) ≤ rate * ∑ t, ind (prior t) := by
  obtain ⟨gate,hit,target,cover,once,early,reads,size⟩ := h
  refine first_read gate hit prior event rate nn cover once early
    (finite_target gate hit target rate reads ?_)
  intro i t g
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact size i t g

theorem single_word (prior event : Words n → Prop) (gate hit : Fin n → Words n → Prop)
    (target : Fin n → Words n → Answer)
    (cover : ∀ t, event t → ∃ i, hit i t)
    (once : ∀ t i j, gate i t → gate j t → i = j)
    (early : ∀ t i, gate i t → prior t)
    (reads : ∀ i t a, hit i (Function.update t i a) → gate i t ∧ a = target i t) :
    ReadAfter prior event (floorQ^2) := by
  refine ⟨gate,hit,fun i t => {target i t},cover,once,early,?_,?_⟩
  · intro i t a h
    exact ⟨(reads i t a h).1,mem_singleton.mpr (reads i t a h).2⟩
  · intro i t _
    rw [card_singleton]
    decide +kernel

theorem first_bound {event : Words n → Prop} {rate : ℚ}
    (h : ReadAfter (fun _ => True) event rate) (nn : 0 ≤ rate) :
    (∑ t, ind (event t)) ≤ Fintype.card (Words n) * rate := by
  simpa only [ind, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_comm rate]
    using h.bound nn

theorem paired {event : Words n → Prop} {rate : ℚ} (nn : 0 ≤ rate)
    (order : ∃ earlier : Words n → Prop,
      (ReadAfter (fun _ => True) earlier (floorQ^2) ∧ ReadAfter earlier event rate) ∨
      (ReadAfter (fun _ => True) earlier rate ∧ ReadAfter earlier event (floorQ^2))) :
    (∑ t, ind (event t)) ≤ Fintype.card (Words n) * (floorQ^2 * rate) := by
  have sq : 0 ≤ floorQ^2 := sq_nonneg _
  obtain ⟨earlier,⟨h,g⟩ | ⟨h,g⟩⟩ := order
  · refine (g.bound nn).trans ((mul_le_mul_of_nonneg_left (first_bound h sq) nn).trans ?_)
    exact le_of_eq (by ring)
  · refine (g.bound sq).trans ((mul_le_mul_of_nonneg_left (first_bound h nn) sq).trans ?_)
    exact le_of_eq (by ring)

theorem tape_links (cap : n ≤ 2^127) (event : Words n → Prop)
    (first : Fin n → Words n → Prop) (two : OrderedTimes n → Words n → Prop)
    (three : OrderedTimes n → Fin 3 → Words n → Prop)
    (cover : ∀ z, event z → (∃ i, first i z) ∨ ∃ p, two p z ∨ ∃ j, three p j z)
    (hf : ∀ i, ReadAfter (fun _ => True) (first i) (floorQ^2))
    (ht : ∀ p, ∃ earlier : Words n → Prop,
      ReadAfter (fun _ => True) earlier doubleRate ∧ ReadAfter earlier (two p) (floorQ^2))
    (hu : ∀ p j, ∃ earlier : Words n → Prop,
      (ReadAfter (fun _ => True) earlier (floorQ^2) ∧ ReadAfter earlier (three p j) tripleRate) ∨
      (ReadAfter (fun _ => True) earlier tripleRate ∧ ReadAfter earlier (three p j) (floorQ^2))) :
    (∑ t, ind (event t)) ≤ Fintype.card (Words n) * (6 * n * floorQ^2) := by
  have d : 0 ≤ doubleRate := by decide +kernel
  have r : 0 ≤ tripleRate := by decide +kernel
  simpa only [card_univ] using
    link_group univ cap event first two three (fun z _ => cover z)
      (fun i => by rw [card_univ]; exact first_bound (hf i) (sq_nonneg _))
      (fun p => by
        rw [card_univ]
        obtain ⟨a,h⟩ := ht p
        exact paired d ⟨a,.inr h⟩)
      (fun p j => by rw [card_univ]; exact paired r (hu p j))

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
