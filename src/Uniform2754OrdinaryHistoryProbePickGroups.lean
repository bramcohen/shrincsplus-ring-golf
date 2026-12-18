import Uniform2754OrdinaryHistoryProbePickReview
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

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)



open PhysicalRanks
variable {X : Type} [DecidableEq X]
    (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (m : Paired.Mask) (s : Selection)
    (p : X → Path) (w : Path) (Z : H → Finset X)


variable {P R : Finset (H → X)} {S V : Finset H} {score : H → ℕ}

theorem nearPool (sub : R ⊆ Fintype.piFinset Z)
    (ok : ValidGroup (fun a => nearHit (p ∘ a) w (28+d.val)) (common r b) R S V P score) :
    P ⊆ Fintype.piFinset (Pool.poolAt p w d Z none (widen none V) score) := by
  intro a ha
  refine Fintype.mem_piFinset.mpr (fun j => ?_)
  have z := Fintype.mem_piFinset.mp (sub (ok.subset ha)) j
  change a j ∈ Pool.poolAt p w d Z none V score j
  unfold Pool.poolAt
  by_cases hj : j ∈ V
  · rw [if_pos hj]
    refine mem_filter.mpr ⟨z,?_⟩
    rw [if_neg (by simp)]
    exact ok.hit a ha j hj
  rw [if_neg hj]
  exact z

theorem farPool (sub : R ⊆ Fintype.piFinset Z) (y : H)
    (ok : ValidGroup (fun a => farHit (p ∘ a) w (28+d.val)) ((common r b).erase y)
      (R.filter fun a => markAt ((p ∘ a) y) w (28+d.val) 0 0) S V P score) :
    P ⊆ Fintype.piFinset (Pool.poolAt p w d Z (some y) (widen (some y) V) score) := by
  intro a ha
  refine Fintype.mem_piFinset.mpr (fun j => ?_)
  obtain ⟨aR,hroot⟩ := mem_filter.mp (ok.subset ha)
  have z := Fintype.mem_piFinset.mp (sub aR) j
  change a j ∈ Pool.poolAt p w d Z (some y) (insert y V) score j
  unfold Pool.poolAt
  by_cases hj : j ∈ insert y V
  · rw [if_pos hj]
    refine mem_filter.mpr ⟨z,?_⟩
    by_cases h : y=j
    · subst j
      rw [if_pos rfl]
      exact hroot
    rw [if_neg (by simpa using h)]
    exact ok.hit a ha j (mem_insert.mp hj |>.resolve_left (Ne.symm h))
  rw [if_neg hj]
  exact z

#print axioms nearPool
#print axioms farPool
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
