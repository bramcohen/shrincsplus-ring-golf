import Uniform2754BlockSemantics
import Uniform2754BlockValues
namespace Uniform2754.Block
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def core (s : ℕ) (t z : Rank) := ∀ i : Fin 4, i.val < s → i ≠ 2 → hit t z i

theorem helped (s : ℕ) (t z y : Rank) :
    aided s t z y ↔ through s t z ∨ (core s t z ∧ hit t y 2) := by
  constructor
  · intro h
    by_cases a : hit t y 2
    · exact Or.inr ⟨fun i hi ne => (h i hi).resolve_right (fun b => ne b.1),a⟩
    · exact Or.inl fun i hi => (h i hi).resolve_right (by rintro ⟨rfl,b⟩; exact a b)
  · rintro (h|⟨h,b⟩) i hi
    · exact Or.inl (h i hi)
    · by_cases e : i = 2
      · exact Or.inr ⟨e,e.symm ▸ b⟩
      · exact Or.inl (h i hi e)

theorem mixed (s : ℕ) (t : Rank) :
    ∑ z : Rank, count (aided s t z) = count (through s t)*1445 +
      (count (core s t)-count (through s t))*count (fun y => hit t y 2) := by
  let A := univ.filter (through s t)
  let B := univ.filter (core s t)
  have hab : A ⊆ B := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,fun i hi _ => (mem_filter.mp hz).2 i hi⟩
  have hB : ∑ z ∈ B, count (aided s t z) = ∑ z : Rank, count (aided s t z) := by
    apply sum_subset (subset_univ _)
    intro z _ hn
    have b : ¬core s t z := by simpa [B] using hn
    have a : ¬through s t z := fun h => b fun i hi _ => h i hi
    simp [count,helped,a,b]
  rw [← hB,← sum_sdiff hab,add_comm]
  congr 1
  · calc
      _ = ∑ _z ∈ A, (1445:ℕ) := by
        apply sum_congr rfl
        intro z hz
        have a : through s t z := (mem_filter.mp hz).2
        simp [count,helped,a,Rank]
      _ = _ := by simp [A,count]
  · calc
      _ = ∑ _z ∈ B \ A, count (fun y => hit t y 2) := by
        apply sum_congr rfl
        intro z hz
        have a : ¬through s t z := by simpa [A] using (mem_sdiff.mp hz).2
        have b : core s t z := (mem_filter.mp (mem_sdiff.mp hz).1).2
        simp [count,helped,a,b]
      _ = _ := by rw [sum_const,smul_eq_mul,card_sdiff_of_subset hab]; rfl

theorem extra_eq (t : Rank) : extra 2 t.val = ∑ z : Rank, count (aided 4 t z) := by
  rw [mixed,extra,all_eq,exc_eq,only_eq]
  have h : core 4 t = (fun z => ∀ i, i ≠ 2 → hit t z i) := by
    funext z
    exact propext ⟨fun a i => a i i.isLt,fun a i _ => a i⟩
  rw [h]

theorem partial_eq (t : Rank) : partialExit t.val = ∑ z : Rank, count (aided 3 t z) := by
  rw [mixed,partialExit,end_eq,two_eq,only_eq]
  have h : core 3 t = through 2 t := by
    funext z
    exact propext ⟨fun a i hi => a i (by omega) (by omega),fun a i hi ne => a i (by omega)⟩
  rw [h]
end
end Uniform2754.Block
