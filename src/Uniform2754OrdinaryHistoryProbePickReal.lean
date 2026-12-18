import Uniform2754OrdinaryHistoryProbePickProject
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
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D]
  {start : H → Choice} {b : H → Run} {A B : Chart}

theorem packetDirect (v : Vector11 → ℚ) (low : ∀ j,0 ≤ v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow PairBid p w q) (labels : Fin n → H)
    (f : Job D H) (y : Named D A.D B.D start b)
    (early : ∀ i,∃ k,labels k=(Assignment.front start b y).2 i)
    (late : ∀ i,∃ k,labels k=back start b y i)
    (member : ∀ e ∈ picks A B,∀ k,
      projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels e k ∈ (a k).choices)
    (bound : ∀ e ∈ picks A B,
      f (Assignment.front start b y).1 (writeAt (Assignment.front start b y).2 e.1) (writeAt (back start b y) e.2) ≤
      fixed v C a (projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels e)) :
    packet start b A B f y ≤ direct v C a := by
  let Y := projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels
  rw [byChoice]
  trans ∑ i ∈ (picks A B).image Y, fixed v C a i
  · rw [sum_image (projectInj (A:=A) (B:=B) _ _ _ early late).injOn]
    have h := sum_le_sum bound
    rw [picks,sum_product] at h
    exact h
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => fixedLow v low C a hi)
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact Fintype.mem_piFinset.mpr (member e he)

#print axioms packetDirect
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
