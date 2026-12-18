import Uniform2754BlockExact
import Uniform2754BlockPrice

namespace Uniform2754.Transition
open Short2755.Primary.RootGame.Alias29.Reentry
open BlockCut BlockCut.Correction Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
abbrev Mask := Finset (Fin 4)

def suffix (A B : Mask) := B ⊆ A ∧ ∀ i ∈ A, ∀ j ∈ B, j ≤ i → i ∈ B

theorem firstLoss {A B X Y : Mask} (h : suffix A B)
    (sub : Y ⊆ X) (ne : X.Nonempty) (keep : X.min' ne ∈ Y)
    (lost : X ⊆ A ∧ ¬ X ⊆ B) : Y ⊆ A ∧ ¬ Y ⊆ B := by
  refine ⟨sub.trans lost.1,fun y => lost.2 ?_⟩
  intro i hi
  exact h.2 i (lost.1 hi) _ (y keep) (X.min'_le i hi)

def increment (f : Mask → ℚ) (c : Fin 4 → ℚ) :=
  ∀ i : Fin 4, ∀ E : Mask, (∀ j ∈ E, i < j) → insert i E ≠ univ →
    f (insert i E) - f E ≤ c i

theorem telescope (f : Mask → ℚ) (c : Fin 4 → ℚ) (hc : increment f c)
    (A B : Mask) (h : suffix A B) (full : A = univ → B = univ) :
    f A ≤ f B + ∑ i ∈ A \ B, c i := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases e : A = B
    · simp [e]
    have n : A.Nonempty := by
      by_contra! z
      exact e (Subset.antisymm (by simp [z]) h.1)
    let i := A.min' n
    have mem : i ∈ A := A.min'_mem n
    have out : i ∉ B := fun hi => e (Subset.antisymm
      (fun j hj => h.2 j hj i hi (A.min'_le j hj)) h.1)
    have proper : A ≠ univ := by
      intro ha
      exact e (ha.trans (full ha).symm)
    have h' : suffix (A.erase i) B := by
      refine ⟨fun j hj => mem_erase.mpr ⟨?_,h.1 hj⟩,?_⟩
      · rintro rfl; exact out hj
      · intro j hj
        exact h.2 j (mem_erase.mp hj).2
    have q := ih (A.erase i) (erase_ssubset mem) h' (fun a => by
      have t : i ∈ A.erase i := by rw [a]; simp
      exact absurd t (notMem_erase i A))
    have ge : ∀ j ∈ A.erase i, i < j := fun j hj =>
      lt_of_le_of_ne (A.min'_le j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
    have p := hc i (A.erase i) ge (by rwa [insert_erase mem])
    rw [insert_erase mem] at p
    have r : A \ B = insert i (A.erase i \ B) := by
      ext j
      by_cases b : j=i
      · subst j; simp [mem,out]
      · simp [b]
    rw [r,sum_insert (by simp)]
    linarith

variable {H : Type} [Fintype H] (r : H → Run) (tag : H → Fin 4 → ℕ) (target : Fin 4 → ℕ)

theorem cutSuffix (X : Mask) :
    suffix (misses X (exactAt r tag target)) (misses X (cutAt r tag target)) := by
  constructor
  · intro i hi
    obtain ⟨m,n⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,fun a => n (Or.inl a)⟩
  intro i hi j hj le
  obtain ⟨m,n⟩ := mem_filter.mp hi
  have z := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨m,?_⟩
  rintro (a|a)
  · exact n a
  · have b := card_le_card (oldMono r le)
    exact z (Or.inr (by omega))

#print axioms telescope
#print axioms cutSuffix
end
end Uniform2754.Transition
