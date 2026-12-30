import Uniform2752LargeFirstReadGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable [DecidableEq P] [DecidableEq N] {n : ℕ} (e : Fin n ≃ Visits t c P N)

variable (z : Fin 11)

local notation "enterAt" => (fromEntry (t := t) (c := c) (P := P) (N := N) z)
local notation "extraAt" => (fromExtra (t := t) (c := c) (P := P) (N := N) z)

variable (sorted : Monotone (fun a => priority (b.loc (e a))))
include sorted

theorem entries_first (i : Fin (t.state z.castSucc).1.val)
    (a : Fin ((t.arrivals z).val - must (compulsory c z))) :
    e.symm (enterAt i) < e.symm (extraAt a) := by
  by_contra! le
  have bad := sorted le
  simp only [e.apply_symm_apply] at bad
  have dur₁ : (b.loc (enterAt i)).start < (b.loc (enterAt i)).finish :=
    (p.run_times k t r c x (.inl ⟨z,i⟩)).2.1
  have dur₂ : (b.loc (extraAt a)).start < (b.loc (extraAt a)).finish :=
    (p.run_times k t r c x (.inr (.inl ⟨z,a⟩))).2.1
  have start : (b.loc (enterAt i)).start ≤ (b.loc (extraAt a)).start :=
    (p.extra_time k t r c x ⟨z,a⟩).1
  have yes : (b.loc (enterAt i)).continued = true := rfl
  have no : (b.loc (extraAt a)).continued = false := rfl
  simp only [priority,if_neg dur₁.ne,if_neg dur₂.ne,yes,no,Bool.false_eq_true,if_true,if_false] at bad
  omega

theorem deduction_card (a : Fin ((t.arrivals z).val - must (compulsory c z))) :
    (beforeSet (number e) (groupAt t c P N z) (extraAt a)).card =
      (t.state z.castSucc).1.val + (beforeSet (number e ∘ extraAt) univ a).card := by
  have dis : Disjoint (univ.image enterAt) (univ.image extraAt) := by
    rw [disjoint_left]
    intro y hy ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,eq⟩ := mem_image.mp ha
    cases eq
  have early : ∀ y ∈ univ.image enterAt, e.symm y < e.symm (extraAt a) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact b.entries_first e z sorted i a
  unfold groupAt
  rw [earlier_union e _ _ _ dis early,before_image e extraAt (extra_inj z),
    card_image_of_injective _ (enter_inj z),card_univ,Fintype.card_fin]

#print axioms deduction_card
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
