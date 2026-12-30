import SignLogCapLowerLedger2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure Account where
  len : ℕ → ℕ
  swept : ℕ → ℕ

namespace Account
variable {l : Layer} {a : Account} {j : ℕ}

structure Valid (l : Layer) (a : Account) : Prop where
  length : ∀ i, 2 ≤ i → i < count l → a.len i ≤ capacity l i
  scans : ∀ i ∈ below l, a.swept i ≤ side l i ^ 2

def total (l : Layer) (a : Account) :=
  ∑ i ∈ pairs l, (a.len (2*i) + a.len (2*i+1))

def cost (l : Layer) (a : Account) :=
  (∑ i ∈ below l, (4*a.swept i + 7*(tri (a.len (2*i)) + tri (a.len (2*i+1))))) +
    10*(256*(a.len 2 + a.len 3)) + 512*total l a

def empty : Account := ⟨fun _ => 0,fun _ => 0⟩

theorem zero (l : Layer) : Valid l empty ∧ total l empty = 0 ∧ cost l empty = 0 := by
  refine ⟨⟨fun _ _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _⟩,?_,?_⟩ <;>
    simp [cost,total,empty,tri]

theorem Valid.sides (h : Valid l a) (hj : j ∈ pairs l) :
    a.len (2*j) ≤ side l j ∧ a.len (2*j+1) ≤ side l j := by
  have bounds := mem_Ico.mp hj
  exact ⟨h.length _ (by omega) (by omega),
    (h.length _ (by omega) (by omega)).trans_eq (siblings l hj)⟩

theorem Valid.room (h : Valid l a) : total l a ≤ slots l := by
  rw [← slot_count]
  exact sum_le_sum (fun i hi => by have := h.sides hi; omega)

theorem Valid.budget (h : Valid l a) :
    2*total l a ≤ 2*slots l ∧ cost l a + 252*slots l ≤ work l := by
  have room := h.room
  refine ⟨by omega,?_⟩
  unfold cost
  rw [Nat.add_assoc]
  refine ledger (a := a.swept)
    (b := fun i => tri (a.len (2*i)) + tri (a.len (2*i+1))) ?_ ?_ (by omega)
  · intro i hi
    have mem := mem_Ico.mp hi
    have s := h.sides (j := i) (mem_Ico.mpr ⟨by omega,mem.2⟩)
    exact ⟨h.scans i hi,older s.1 s.2⟩
  · have root : 1 ∈ pairs l := by cases l <;> decide
    have r := h.sides root
    change a.len 2 ≤ capacity l 2 ∧ a.len 3 ≤ capacity l 2 at r
    omega

#print axioms zero
#print axioms Valid.budget
end Account
end Alias29.U2752.LogHeap.Meter
