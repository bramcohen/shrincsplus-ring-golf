import Uniform2754ChainPrefixProofBound
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


def stack (p q : Half) : ℕ → List Half
  | 0 => []
  | n+1 => q :: List.replicate n p

theorem safeMap {α : Type} (f : α → Half) (h : ∀ i, 0 ≤ f i) (xs : List α) :
    Safe (xs.map f) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact h i

theorem repeated {α : Type} (f : α → Half) (h : ∀ i, 0 ≤ f i) (xs : List α)
    (p : Half) (l : ∀ i ∈ xs, f i ≤ p) :
    Below (xs.map f) (List.replicate xs.length p) := by
  induction xs with
  | nil => intro F _ a b;exact le_rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.map_cons]
    exact push (h x) (l x (by simp)) (safeMap f h xs)
      (ih (fun i hi => l i (List.mem_cons_of_mem _ hi)))

theorem pile {α : Type} [DecidableEq α] (f : α → Half) (h : ∀ i, 0 ≤ f i) (s : Finset α)
    (p q : Half) (l : ∀ i ∈ s, f i ≤ q)
    (single : ∀ i ∈ s, ¬ f i ≤ p → ∀ j ∈ s, ¬ f j ≤ p → i=j) :
    Below (s.toList.map f) (stack p q s.card) := by
  by_cases e : s.Nonempty
  · obtain ⟨i,hi,t⟩ : ∃ i ∈ s, ∀ j ∈ s.erase i, f j ≤ p := by
      by_cases z : ∃ i ∈ s, ¬ f i ≤ p
      · obtain ⟨i,hi,u⟩ := z
        exact ⟨i,hi,fun j hj => by
          obtain ⟨ne,hj⟩ := mem_erase.mp hj
          exact Classical.byContradiction fun b => ne (single i hi u j hj b).symm⟩
      obtain ⟨i,hi⟩ := e
      exact ⟨i,hi,fun j hj => Classical.byContradiction fun b => z ⟨j,(mem_erase.mp hj).2,b⟩⟩
    have perm : s.toList.Perm (i :: (s.erase i).toList) := by
      apply (List.perm_ext_iff_of_nodup s.nodup_toList (List.nodup_cons.mpr ⟨by simp, nodup_toList _⟩)).mpr
      intro j
      by_cases d : j=i
      · simp [d,hi]
      simp [d]
    apply exchange (perm.map f)
    have size : s.card = (s.erase i).toList.length+1 := by
      simpa using perm.length_eq
    rw [size,stack,List.map_cons]
    exact push (h i) (l i hi) (safeMap f h _)
      (repeated f h _ p (fun j hj => t j (mem_toList.mp hj)))
  · simp only [not_nonempty_iff_eq_empty.mp e,card_empty,stack,toList_empty,List.map_nil]
    intro F _ a b
    exact le_rfl

#print axioms pile
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
