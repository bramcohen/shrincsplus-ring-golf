import Uniform2754OrdinaryHistoryProbePickRestored
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq X]
    {b : H → Run} {r : H → Choice} {A B : Chart} (d : Fin 4) (Z : H → Finset X)
    (e : N ⊕ Fin n ≃ H) (C : N → Center.Row p w) (q : Vector11)
    (outside : ∀ j,e (.inl j) ∉ eligibleLate b) (fixedC : ∀ j,Z (e (.inl j))=(C j).pool)
    (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)

open Wide.History2754.Witness.Discount (Selection)
variable (Q z : ℕ)
    (m : Paired.Mask) (x : Row H 8) (s : Selection)



open Wide.History2754.Witness

def amount :=
  Reentry.avg fun x : Row H 8 => contest Q z d r s (nearMenu (r:=r) (b:=b) d Z e C q Q z m x s)
    (farMenu (r:=r) (b:=b) d Z e C q Q z m x s)

include outside fixedC in
theorem physical (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset Z)
    (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ Q) (valid : Wave.valid Q z)
    (hx : ∀ a ∈ R,∀ j,Choice.Matches (p (a j)) w 28 (r j))
    (hy : ∀ a ∈ R,∀ j,Models (p (a j)) w 32 (b j)) :
    mean2 (fun y t => ∑ a ∈ R,Wide.History2754.Witness.verifiedSuffix d (futurePath w y t false false) m (p ∘ a)) ≤
      amount (r:=r) (b:=b) d Z e C q Q z m s := by
  let g := fun (y t : Quad) x => rowAverage (r:=r) (b:=b) d Z Q z m x s
    (futurePath w y t false false) p
  trans mean2 (fun y t => Reentry.avg (g y t))
  · apply Reentry.avgMono
    intro y
    apply Reentry.avgMono
    intro t
    exact pricedPopulation Q z d r b m s p (futurePath w y t false false) Z R sub prior hq valid
      (fun a ha j => Pool.matchFuture _ _ _ _ _ (hx a ha j))
      (fun a ha j => Pool.upTo _ _ _ _ _ le_rfl _ (hy a ha j))
  rw [meanSwitch g]
  apply Reentry.avgMono
  intro x
  exact (restoredAverage (r:=r) d Z e C q outside fixedC Q z m x s).le

#print axioms physical
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
