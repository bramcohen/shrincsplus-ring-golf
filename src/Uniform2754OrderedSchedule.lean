import Uniform2754OrderedDebits
import Uniform2754OrderedSlots

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

/-- A slot describes a physical prefix event, shared by every size and date in
its reserve row. The slot number can include the adaptive grant bits. -/
abbrev Schedule := Fin 3 → (n : ℕ) → (p : ℕ) → Slot p → Ticket → Bucket n → Prop

def batchOf (j : ℕ) : ℕ := if j < 32 then 0 else 1

variable (S : Schedule)

def smallEvent (k : Fin 3) (n p : ℕ) (i : Slot p) (y : Ticket) (b : Bucket n) :=
  avg (fun a => probability (S k n p i a)) ≤ epsilon (p,k.val,n) ∧ S k n p i y b

/-- Only discard events fitting the row threshold. A larger event stays in
the retained bound, even if some numerical implementation skipped it. -/
def discard : Omission := fun k n j _ y b =>
  ∃ i : Slot (batchOf j), smallEvent S k n (batchOf j) i y b

theorem small_bound (k : Fin 3) (n p : ℕ) (i : Slot p) :
    avg (fun y => probability (smallEvent S k n p i y)) ≤ epsilon (p,k.val,n) := by
  unfold smallEvent
  by_cases h : avg (fun y => probability (S k n p i y)) ≤ epsilon (p,k.val,n)
  · simp only [h,true_and]
  simp only [h,false_and]
  have z : probability (fun _ : Bucket n => False) = 0 := by
    simp [probability,avg,Contacts.Masks.ind]
  simp only [z,avgConst]
  simp only [epsilon]
  split <;> positivity

theorem schedule_paid (proj : Selector) : Omitted proj (discard S) := by
  rintro ⟨p,k,n⟩ hx _
  unfold EndTable.reserveCells at hx
  obtain ⟨hp,hk,_⟩ := (show p ∈ Icc 0 1 ∧ k ∈ Icc 0 2 ∧ n ∈ Icc 29 77 from by
    simpa only [mem_product] using hx)
  have hp' := (mem_Icc.mp hp).2
  have hk' := (mem_Icc.mp hk).2
  let u := width (p,k,n)
  have hu : u.val = k := Nat.mod_eq_of_lt (show k < 3 by omega)
  let E : Slot p ≃ Fin (places (p,k,n)) := Fintype.equivFinOfCardEq (slot_card (p,k,n))
  refine ⟨fun i => smallEvent S u n p (E.symm i),?_,?_⟩
  · rintro y b ⟨z,hz,_,_,e⟩
    unfold rows at hz
    have h := (mem_product.mp (mem_filter.mp hz).1).1
    have day : batchOf z.1 = p := by
      change z.1 ∈ (if p = 0 then Ico 26 32 else Ico 32 36) at h
      unfold batchOf
      split at h <;> rw [mem_Ico] at h <;> split <;> omega
    unfold discard at e
    rw [day] at e
    obtain ⟨i,h⟩ := e
    exact ⟨E i,by dsimp only; rw [E.symm_apply_apply]; exact h⟩
  intro i
  simpa only [hu] using small_bound S u n p (E.symm i)

#print axioms schedule_paid
end
end Uniform2754.PriceBridge.OrderedReserve
