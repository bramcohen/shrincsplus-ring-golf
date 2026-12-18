import Uniform2754OrdinaryHistoryProbePickBound
import Uniform2754OrdinarySelected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

structure Scored (H : Type) where
  D : Type
  count : Fintype D
  eq : DecidableEq D
  apply : (D ↪ H) → (H → ℕ) → H → ℕ

attribute [instance] Scored.count Scored.eq

abbrev Tip (H : Type) := Finset H → (H → ℕ) → ℚ

def noneScored : Scored H := ⟨Empty,inferInstance,inferInstance,fun _ s => s⟩

def pushScores (D : Type) [Fintype D] [DecidableEq D] (h : ℕ) (a : Scored H) : Scored H :=
  ⟨D ⊕ a.D,inferInstance,inferInstance,fun v s =>
    a.apply (separate v).2 (record s (univ.image (separate v).1) h)⟩

def groupedTip (B : Tip H) (S V : Finset H) (s : H → ℕ) (a : Scored H) :=
  ∑ v ∈ available a.D S,B (V ∪ univ.image v) (a.apply v s)

theorem stopTip (B : Tip H) (S V : Finset H) (s : H → ℕ) :
    groupedTip B S V s noneScored = B V s := by
  have e (v : Empty ↪ H) : univ.image v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨j,_⟩ := mem_image.mp hi
    exact nomatch j
  have av : available Empty S=univ := eq_univ_of_forall (fun v =>
    mem_filter.mpr ⟨mem_univ _,by rw [e]; exact empty_subset _⟩)
  change (∑ v ∈ available Empty S,B (V ∪ univ.image v) s) = _
  simp only [av,e,union_empty,sum_const,card_univ,
    Fintype.card_embedding_eq,Fintype.card_empty,Nat.descFactorial_zero,one_smul]

theorem imageParts {D E : Type} [Fintype D] [Fintype E] (v : D ⊕ E ↪ H) :
    univ.image v = univ.image (separate v).1 ∪ univ.image (separate v).2 := by
  ext i
  rw [mem_union,mem_image,mem_image,mem_image]
  constructor
  · rintro ⟨(d|e),_,rfl⟩
    · exact Or.inl ⟨d,mem_univ _,rfl⟩
    exact Or.inr ⟨e,mem_univ _,rfl⟩
  rintro (⟨d,_,rfl⟩|⟨e,_,rfl⟩)
  · exact ⟨.inl d,mem_univ _,rfl⟩
  exact ⟨.inr e,mem_univ _,rfl⟩

theorem pushScoresTip (B : Tip H) (S V : Finset H) (s : H → ℕ)
    (D : Type) [Fintype D] [DecidableEq D] (h : ℕ) (a : Scored H) :
    groupedTip B S V s (pushScores D h a) =
    ∑ v ∈ available D S,
      groupedTip B (S \ univ.image v) (V ∪ univ.image v) (record s (univ.image v) h) a := by
  let F := fun t : (Σ _ : D ↪ H,a.D ↪ H) =>
    B (V ∪ univ.image t.1 ∪ univ.image t.2) (a.apply t.2 (record s (univ.image t.1) h))
  calc
    _ = ∑ v ∈ available (D ⊕ a.D) S,F (separate v) := by
      change (∑ v ∈ available (D ⊕ a.D) S,B (V ∪ univ.image v) (a.apply (separate v).2
        (record s (univ.image (separate v).1) h))) = _
      apply sum_congr rfl
      intro v _
      rw [imageParts v,←union_assoc]
    _ = ∑ t ∈ (available (D ⊕ a.D) S).image separate,F t := by rw [sum_image separateInj.injOn]
    _ = _ := by rw [slices,sum_sigma];rfl

#print axioms pushScoresTip
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
