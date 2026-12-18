import Uniform2754OrdinaryHistoryProbePickGroups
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


theorem finePopulation (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset Z)
    (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ q) (valid : Wave.valid q z)
    (hx : ∀ a ∈ R,∀ j,Choice.Matches (p (a j)) w 28 (r j))
    (hy : ∀ a ∈ R,∀ j,Models (p (a j)) w 32 (b j)) :
    (∑ a ∈ R,Witness.verifiedSuffix d w m (p ∘ a)) ≤
      numerical q z d r b s (quoted q z d r b m s p w Z) := by
  refine (combinedPrice (m:=m) (w:=w) (r:=r) (b:=b) s.early s.fuel7 (fun a => p ∘ a) R
    prior hq valid hx hy (fun x => fine8 q z b x s.late s.fuel8) s.first s.depth).trans ?_
  let F := fun P : Finset (H → X) => fun V => ∑ a ∈ P,rawLate q z d r b m s w (p ∘ a) V
  let B := quoted q z d r b m s p w Z
  let i := 28+d.val
  let U := common r b
  have small (S V P score)
      (ok : ValidGroup (fun a => nearHit (p ∘ a) w i) U R S V P score) :
      F P V ≤ 1 * B none V score := by
    rw [one_mul]
    exact rawBound q z d r b m s p w Z none V score P (nearPool d r b p w Z sub ok)
  have large (y : H) (S V P score)
      (ok : ValidGroup (fun a => farHit (p ∘ a) w i) (U.erase y)
        (R.filter fun a => markAt ((p ∘ a) y) w i 0 0) S V P score) :
      F P (insert y V) ≤ 1 * B (some y) V score := by
    rw [one_mul]
    exact rawBound q z d r b m s p w Z (some y) V score P (farPool d r b p w Z sub y ok)
  unfold totalBill numerical
  dsimp only
  apply add_le_add
  · rw [← one_mul (priceTree _ _ _ _ _ _ _ _)]
    exact priceTreeBound _ F _ 1 small _ _ _ ⟨by simp,by simp [U,common],Subset.refl _,by simp,by simp⟩
  apply sum_le_sum
  intro y _
  rw [← one_mul (priceTree _ _ _ _ _ _ _ _)]
  exact priceTreeBound _ (fun P V => F P (insert y V)) _ 1 (large y) _ _ _
    ⟨by simp,by simp [U,common],Subset.refl _,by simp,by simp⟩

#print axioms finePopulation
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
