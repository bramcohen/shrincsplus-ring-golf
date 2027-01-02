import Uniform2752LargeFirstReadRejected

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def timed (c : Change) := ∀ s, c = .free s → s < 44

def retainedSlots (c : Change) (M : Fin 11 → Miss) (z : Fin 11) :=
  (erased c z).elim (M z) (M z).erase

theorem retained_iff {c : Change} (hc : timed c) (M : Fin 11 → Miss) (z : Fin 11) (i : Fin 4) :
    i ∈ retainedSlots c M z ↔ i ∈ M z ∧ c ≠ .free (Front.slot z i) := by
  cases c with
  | normal => simp [retainedSlots,erased]
  | forced s => simp [retainedSlots,erased]
  | free s =>
    have hs := hc s rfl
    have eq : s = Front.slot z i ↔ z = block s ∧ i = Cases.step s := by
      constructor
      · rintro rfl
        rw [block_slot,step_slot]; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        change s = 4 * (s / 4 % 11) + s % 4
        omega
    by_cases h : z = block s
    · subst z; simp [retainedSlots,erased,eq,and_comm]
    · simp [retainedSlots,erased,h,eq]

def slotLabel (u : Σ _ : Fin 11, Fin 4) := Front.slot u.1 u.2

theorem slot_injective : Function.Injective slotLabel := by
  rintro ⟨z,i⟩ ⟨v,a⟩ eq
  change Front.slot z i = Front.slot v a at eq
  have hz := congrArg block eq
  have hi := congrArg Cases.step eq
  rw [block_slot,block_slot] at hz
  rw [step_slot,step_slot] at hi
  subst v a
  rfl

def charged (c : Change) (M : Fin 11 → Miss) :=
  (univ.sigma (retainedSlots c M)).image slotLabel

theorem paid_erase (j : ℕ) (M : Fin 11 → Miss) {c : Change} (hc : timed c) :
    paidDates j M c = (charged c M).erase j := by
  ext s
  rw [paidDates,ordinaryDates,mem_filter,mem_filter,mem_range,mem_erase,charged,mem_image]
  constructor
  · rintro ⟨⟨_,ne,z,i,hi,rfl⟩,paid⟩
    exact ⟨ne,⟨z,i⟩,mem_sigma.mpr ⟨mem_univ _,(retained_iff hc M z i).mpr ⟨hi,paid⟩⟩,rfl⟩
  · rintro ⟨ne,⟨z,i⟩,mem,rfl⟩
    obtain ⟨hi,paid⟩ := (retained_iff hc M z i).mp (mem_sigma.mp mem).2
    exact ⟨⟨by change 4*z.val+i.val < 44; omega,ne,z,i,hi,rfl⟩,paid⟩

theorem toll_dates (j : ℕ) (t : Timeline) (M : Fin 11 → Miss) {c : Change}
    (hc : timed c) (ok : passing j t M) (a : Rates) (v : Front) (unit : a.price j = 1) :
    (∏ s : ↥(paidDates j M c), a.price s.val) =
      ∏ z, (a.slots v j z).toll j z (t.state z.castSucc) (t.state z.succ) (erased c z) (M z) := by
  have same : (∏ s ∈ paidDates j M c, a.price s) = ∏ s ∈ charged c M, a.price s := by
    rw [paid_erase j M hc]
    apply prod_subset (erase_subset _ _)
    intro i hi no
    have h : i = j := by by_contra e; exact no (mem_erase.mpr ⟨e,hi⟩)
    exact h.symm ▸ unit
  rw [← prod_attach] at same
  refine same.trans ?_
  rw [charged,prod_image slot_injective.injOn,prod_sigma]
  refine prod_congr rfl fun z _ => ?_
  rw [Slots.toll,if_pos (ok z)]
  rfl

#print axioms toll_dates
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
