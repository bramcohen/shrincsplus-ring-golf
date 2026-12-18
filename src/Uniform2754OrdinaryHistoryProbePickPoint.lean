import Uniform2754OrdinaryHistoryProbePickCenterBox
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

abbrev Quad := ↥(Tree.words 4)
def mean2 (f : Quad → Quad → ℚ) :=
  Reentry.avg fun y => Reentry.avg (f y)

def masked (w : Path) (p : X → Path) (y z : Quad) : Job D H := fun u =>
  fullBid d p (futurePath w y z false false) Z (root u) (univ.image u) (score u)

def restored : Job D H :=
  pathJob uniformRank C q (fun k => e (.inr k))
    (fun u => Pool.poolAt p w d Z (root u) (univ.image u) (score u)) (fun _ => 1)

include outside fixedC in
theorem pointMean (x : Named D A.D B.D r b) (i : A.D → Wide.Ticket) (t : B.D → Wide.Ticket) :
    mean2 (fun y z => masked d Z root score w p y z (Assignment.front r b x).1
      (writeAt (Assignment.front r b x).2 i) (writeAt (back r b x) t)) =
    restored d Z e C q root score (Assignment.front r b x).1
      (writeAt (Assignment.front r b x).2 i) (writeAt (back r b x) t) := by
  unfold mean2 masked fullBid restored pathJob
  simp_rw [Pool.aheadPool,Pool.aheadBox,one_mul]
  apply meanSlice e _ C _ q
  intro j
  exact (Pool.centerBox (p:=p) (w:=w) (Z:=Z) (d:=d) x (e (.inl j)) (outside j)
    (root (Assignment.front r b x).1) (score (Assignment.front r b x).1) i t).trans (fixedC j)

#print axioms pointMean
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
