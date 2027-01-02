import Uniform2754OrdinaryHistoryProbePickMeanSlice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
section
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Full2754.Positive
theorem aheadFrame (w : Path) (y z : List Bool) (i : ℕ) (lo : i < 36) :
    Reentry.Partial.frame (futurePath w y z false false) i = Reentry.Partial.frame w i := by
  have h : (futurePath w y z false false).dir i = w.dir i := by
    simp only [futurePath,if_pos lo]
  simp only [Reentry.Partial.frame,Sibling,h,through36 _ _ _ _ _ _ lo.le]

theorem aheadKeep (w : Path) (y z : List Bool) (i : ℕ) (lo : i ≤ 32) (a : Path) (u : Wide.Ticket) :
    u.keeps i a (futurePath w y z false false) ↔ u.keeps i a w := by
  simp only [Wide.Ticket.keeps,inGroup,aheadFrame w y z (i+u.d.val) (by omega)]

theorem aheadPool (w : Path) (y z : List Bool) (d : Fin 4) (Z : H → Finset X)
    (root : Option H) (V : Finset H) (score : H → ℕ) :
    poolAt p (futurePath w y z false false) d Z root V score = poolAt p w d Z root V score := by
  funext j
  unfold poolAt
  by_cases h : j ∈ V
  · rw [if_pos h,if_pos h]
    ext a
    rw [mem_filter,mem_filter]
    simp only [scoreHit,stripHit,markAt,aheadFrame w y z (28+d.val) (by omega)]
  rw [if_neg h,if_neg h]

theorem aheadBox (w : Path) (y z : List Bool) (Z : H → Finset X) (o : Wide.Bids H) :
    Wide.pairBox p Z (futurePath w y z false false) o = Wide.pairBox p Z w o := by
  funext j
  simp only [Wide.pairBox,aheadKeep w y z 28 (by decide),aheadKeep w y z 32 le_rfl]
end

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
theorem untouched (y : Named D E G r b) (j : H) (outside : j ∉ eligibleLate b) :
    j ∉ firstOwners r b y ∧ j ∉ univ.image (Assignment.front r b y).2 ∧
    j ∉ univ.image (back r b y) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact outside (commonSub r b (y.1 (.inl i)).property)
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact outside (commonSub r b (y.1 (.inr i)).property)
  intro h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact outside (acceptsLate r b y i)

theorem centerBox (y : Named D E G r b) (j : H) (outside : j ∉ eligibleLate b)
    (root : Option H) (score : H → ℕ) (i : E → Wide.Ticket) (t : G → Wide.Ticket) :
    Wide.pairBox p (poolAt p w d Z root (firstOwners r b y) score) w
      (Assignment.both r b y i t) j = Z j := by
  obtain ⟨a,u,v⟩ := untouched y j outside
  have base : poolAt p w d Z root (firstOwners r b y) score j = Z j := if_neg a
  ext x
  rw [Wide.pairBox,mem_filter,base]
  simp [Assignment.both,remote _ _ _ u,remote _ _ _ v]
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
