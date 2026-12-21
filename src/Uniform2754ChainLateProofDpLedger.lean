import Uniform2754ChainLateProofDpWord

/-! The labeled form of a survivor split. Departed lanes are disjoint
from both groups of masks that were live at the preceding date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} [DecidableEq I] {M C S V : Finset I} (m : I → ℕ)

omit [DecidableEq I] in
theorem restrict_masks {g : I → ℕ} (h : ∀ i ∈ S, m i = g i) :
    (maskList m S).Perm (maskList g S) := by
  simpa using mask_map m id g h

theorem departed (sub : S ⊆ C) (M : Finset I) :
    (maskList m ((M ∩ C) \ S) ++ maskList m (M \ C)).Perm (maskList m (M \ S)) := by
  have dis : Disjoint ((M ∩ C) \ S) (M \ C) := by
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp (mem_sdiff.mp a).1).2
  have eq : (M ∩ C) \ S ∪ M \ C = M \ S := by
    ext i
    have h : i ∈ S → i ∈ C := fun hi => sub hi
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  exact eq ▸ mask_union m dis

theorem labeled_split (sub : S ⊆ C) (agree : M ∩ S = M ∩ V) :
    let L := lanes m (M ∩ C)
    let q := partitionMasks m L (S ∩ L.toFinset)
    q.1.Perm (maskList m (M ∩ V)) ∧
    (q.2 ++ maskList m (M \ C)).Perm (maskList m (M \ V)) := by
  obtain ⟨a,b⟩ := mask_partition m (M ∩ C) S
  have eq : M ∩ C ∩ S = M ∩ V := by rw [inter_assoc,inter_eq_right.mpr sub,agree]
  have diff : M \ S = M \ V := by
    ext i
    have e : i ∈ M ∩ S ↔ i ∈ M ∩ V := by rw [agree]
    simp only [mem_inter,mem_sdiff] at *
    tauto
  rw [eq] at a
  have h := departed m sub M
  rw [diff] at h
  exact ⟨a,(b.append (.refl _)).trans h⟩

theorem labeled_step (sub : S ⊆ C) (agree : M ∩ S = M ∩ V) (mask test pad : ℕ) :
    let L := lanes m (M ∩ C)
    let q := partitionMasks m L (S ∩ L.toFinset)
    let p := stepMasks mask test pad q.1 (q.2 ++ maskList m (M \ C))
    let r := stepMasks mask test pad (maskList m (M ∩ V)) (maskList m (M \ V))
    p.1.Perm r.1 ∧ p.2.Perm r.2 :=
  step_perm _ _ _ (labeled_split m sub agree).1 (labeled_split m sub agree).2

#print axioms labeled_step
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
