import Uniform2754OrdinaryHistoryProbePickPerm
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
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment
theorem darkAway {v : H → Status}
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j)) (nz : ∀ j,(Z j).Nonempty)
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j) (v j))
    (j : H) (h : j ∈ eligibleLate b) : (v j).live=false := by
  obtain ⟨x,hx⟩ := nz j
  apply Bool.eq_false_iff.mpr
  intro live
  have e := ((next j).1 x hx).mpr live
  have atEnd := (Reentry.sameCenter (p x) w 32 (3+1)).mpr e
  rw [←Reentry.carry,(mz j x hx).2 3 (by decide),(show b j=.dark from (mem_filter.mp h).2)] at atEnd
  contradiction

theorem ownerAway (U : Finset H) (v : H → Status) (j : H) (h : (v j).live=false)
    (o : Wide.Bids H) : (names U v o j).live=false := by
  unfold names
  split
  · rfl
  cases e : o.1 j <;> cases f : o.2 j <;>
    simp [Wide.pairStatus,Wide.nameAfter,Flex.normalize,h] <;> rfl

#print axioms darkAway
#print axioms ownerAway
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
