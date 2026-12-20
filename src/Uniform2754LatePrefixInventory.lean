import Mathlib.Tactic.Tauto
import Uniform2754LatePrefixReset
import Uniform2754LatePrefixStep

/-! An activation adds precisely the newly counted lanes. New pending
pairs count immediately even though they are observed a date later. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n t : ℕ} {r : Row} {s : State} {B N A T : Finset (Fin n)} {d : Fin n → ℕ}

def observedAt (t : ℕ) (d : Fin n → ℕ) (T : Finset (Fin n)) (i : Fin n) :=
  if i ∈ T then t+1 else d i

theorem book_next {z : ℕ} (le : z ≤ t) (cover : N ∪ T = B ∪ A) :
    book z N (observedAt t d T) = book z B d ∪ A := by
  ext i
  have h := Finset.ext_iff.mp cover i
  simp only [mem_book,mem_union,observedAt] at h ⊢
  by_cases e : i ∈ T
  · rw [if_pos e]
    have up : z < t+1 := by omega
    tauto
  · rw [if_neg e]
    tauto

theorem stale_next {C : Finset (Fin n)} (sub : B ⊆ C) (cover : N ∪ T = B ∪ A) :
    staleSet (C ∪ A) (observedAt t d T) ⊆ staleSet C d := by
  intro i hi
  obtain ⟨e,old⟩ := mem_filter.mp hi
  obtain ⟨all,no⟩ := mem_sdiff.mp e
  have off : i ∉ T := by
    intro h
    have hit : i ∈ N ∪ T := mem_union.mpr (.inr h)
    rw [cover] at hit
    exact no (mem_union.mpr ((mem_union.mp hit).imp_left (@sub i)))
  rw [observedAt,if_neg off] at old
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨all,fun h => no (mem_union.mpr (.inl h))⟩,old⟩

theorem Inventory.advance (h : Inventory r t s B d) (time : ∀ i, d i ≤ t)
    (m : Marks) (v : Move) (cover : N ∪ T = B ∪ A)
    (busy : v.center + 2*v.pending.toNat = N.card)
    (added : v.added = (A \ book (phase r t) B d).card) :
    Entry r (t+1) (target r t s m v) N (observedAt t d T) := by
  have le : phase r t ≤ t := by unfold phase; split <;> omega
  refine ⟨h.lanes,busy,?_,?_,?_⟩
  · rw [phase_next,book_next le cover]
    change s.count + v.added = _
    rw [h.count,added]
    have sub : book (phase r t) B d ⊆ book (phase r t) B d ∪ A := subset_union_left
    have eq := card_sdiff_add_card_eq_card sub
    rw [union_sdiff_left] at eq
    exact (Nat.add_comm _ _).trans eq
  · rw [phase_next,book_next le cover]
    exact le_trans (card_le_card (stale_next (book_sub _ _ _) cover)) h.few
  · intro i
    unfold observedAt
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le (time i)

#print axioms Inventory.advance
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
