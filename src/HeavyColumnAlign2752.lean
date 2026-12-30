import HeavyColumnNames2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {L : Type} [Fintype L] [DecidableEq L] {c n : ℕ} (k : Fin 3)
  (v : (Unit ⊕ L) → Ticket)

def helper (l : L) := Event.terminal k (v (.inr l))
def target := Event.terminal k (v (.inl ()))
def centers := univ.filter fun l => (helper k v l).x = (target k v).x

variable (e : ListKey L c n) (d : Fin n → ↥shifts)

theorem outside {g : Fin n → L} (h : useful (helper k v) (target k v) g d) :
    ∀ i, g i ∉ centers k v := by
  intro i hi
  have a := (mem_filter.mp hi).2
  have b := (h.2.1 i).trans a
  exact (regionEnd (target k v).x).1 (mem_image.mpr ⟨_,(d i).property,b⟩)

theorem positioned (home : leftNames e = centers k v)
    (h : useful (helper k v) (target k v) (extra e) d) :
    aligned k (names e) (target k v).x d v := by
  rintro (_|i)
  · rfl
  cases i with
  | inl i =>
    have mem : e (.inl i) ∈ centers k v := by
      rw [← home]
      exact mem_image_of_mem (fun j => e (.inl j)) (mem_univ i)
    exact (mem_filter.mp mem).2
  | inr i => exact (h.2.1 i).symm

theorem selected (home : leftNames e = centers k v)
    (h : useful (helper k v) (target k v) (extra e) d) : passed k (names e) v := by
  unfold passed
  rw [Contacts.Masks.splitGuard]
  intro i
  rcases h.2.2 i with ⟨l,hl,hit⟩|⟨j,hj⟩
  · have mem : l ∈ centers k v := mem_filter.mpr ⟨mem_univ _,hl⟩
    rw [← home] at mem
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    exact ⟨.inl j,hit⟩
  exact ⟨.inr j,hj⟩

theorem translate (x : Site) (u : Names c n → Column) :
    testColumn x d u = testColumn 0 d u := by
  simp only [testColumn,guard_iff]

#print axioms outside
#print axioms positioned
#print axioms selected
#print axioms translate
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
