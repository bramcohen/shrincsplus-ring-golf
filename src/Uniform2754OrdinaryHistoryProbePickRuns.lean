import Uniform2754OrdinaryHistoryProbePickUnused
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {u b : ℕ} {key : X → Fin u} {M : H → ℚ}
theorem fundedRuns [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (hb : b<11)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) b (M j) (g j))
    (f : (H → Path) → ℚ) (F : (H → Run) → ℚ) (nf : ∀ a,0 ≤ f a)
    (nF : ∀ r ∈ available u b g,0 ≤ F r)
    (step : ∀ r ∈ available u b g,∀ (V : H → Finset X) (N : H → ℚ),
      (∀ j,V j ⊆ S j) → (∀ j,(V j).Nonempty) →
      (∀ j,∀ x ∈ V j,Models (p x) w (4*b) (r j)) →
      (∀ j,Paired.History p key w (V j) (b+1) (N j) ((g j).after b (.plain (r j)) true)) →
      (∀ j,N j = M j * fee u b (g j) (r j)) →
      (∀ j,V j = Paired.sector p w b (S j) (.plain (r j))) →
      (∑ a ∈ Fintype.piFinset V,f (p ∘ a)) ≤ (∏ j,N j)*F r) :
    (∑ a ∈ Fintype.piFinset S,f (p ∘ a)) ≤ (∏ j,M j)*totalFee u b g F := by
  let family := fun r : H → Run => fun j => Paired.sector p w b (S j) (.plain (r j))
  have m (r : H → Run) (j) (x) (hx : x ∈ family r j) :
      Choice.Matches (p x) w (4*b) (.plain (r j)) := (mem_filter.mp hx).2
  have sub (r : H → Run) (j) : family r j ⊆ S j := filter_subset _ _
  have next (r : H → Run) (j) (l : (family r j).Nonempty) :=
    Paired.advance hu hw (hp j) hb (old j) (sub r j) l (m r j) true (allPaid _)
  let A := available u b g
  have take (a : H → X) (h : a ∈ Fintype.piFinset S) :
      ∃ i : ↥A,a ∈ Fintype.piFinset (family i.val) := by
    choose r hr using fun j => classify (p (a j)) w (4*b)
    have z : ∀ j,a j ∈ family r j := fun j =>
      mem_filter.mpr ⟨Fintype.mem_piFinset.mp h j,hr j,trivial⟩
    exact ⟨⟨r,Fintype.mem_piFinset.mpr fun j => List.mem_toFinset.mpr (next r j ⟨_,z j⟩).1⟩,
      Fintype.mem_piFinset.mpr z⟩
  have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
  refine (splitSum _ (fun i : ↥A => Fintype.piFinset (family i.val)) take
    (fun a => f (p ∘ a)) (fun _ => nf _)).trans ?_
  rw [totalFee,mul_sum]
  conv_rhs => rw [←sum_attach]
  apply sum_le_sum
  intro i _
  let r := i.val
  rw [←mul_assoc,←prod_mul_distrib]
  by_cases ne : ∀ j,(family r j).Nonempty
  · exact step r i.property _ _ (sub r) ne (fun j x hx => (m r j x hx).1)
      (fun j => (next r j (ne j)).2) (fun _ => rfl) (fun _ => rfl)
  have e : Fintype.piFinset (family r)=∅ := eq_empty_of_forall_notMem
    (fun a ha => ne (fun j => ⟨_,Fintype.mem_piFinset.mp ha j⟩))
  change (∑ a ∈ Fintype.piFinset (family r),_) ≤ _
  rw [e,sum_empty]
  exact mul_nonneg (prod_nonneg fun j _ => mul_nonneg (nz j) (Paired.costPos ..)) (nF _ i.property)
#print axioms fundedRuns
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
