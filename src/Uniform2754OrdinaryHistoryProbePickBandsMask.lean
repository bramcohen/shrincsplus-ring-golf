import Uniform2754OrdinaryHistoryProbePickBands
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def tag (s : Bool) (l : Mask) (a : ℕ) : Band :=
  if s then 4 else if l.Nonempty then 3 else if a ≤ 3 then 0 else if a ≤ 7 then 1 else 2

def last (u k : ℕ) (C : RowCost H) (s : Bool) (l : Mask) (a : ℕ) (j : Band) :
    Witness.Strategy H := fun m g r =>
  let h := afterwards 7 g defer r
  plainKeep u 8 k h fun z =>
    if tag s l (max (max a (Paired.History2754Arrival.count g r)) (Paired.History2754Arrival.count h (Choice.plain ∘ z))) = j then
      limitedRow C m g r z else 0

theorem collectLast (u k : ℕ) (C : RowCost H) (s : Bool) (l : Mask) (a : ℕ)
    (m : Mask) (g : H → Status) (r : H → Choice) :
    lastKept u k C m g r = ∑ j,last u k C s l a j m g r := by
  unfold lastKept last plainKeep
  try dsimp only
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  by_cases e : Paired.History2754Arrival.count (afterwards 7 g defer r) (Choice.plain ∘ x) < k
  · simp only [if_pos e]
    simp
  simp only [if_neg e,sum_const_zero]

def mask (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H)
    (s : Bool) (a : ℕ) (j : Band) :=
  jointSum g u 7 f l defer (Paired.History2754Arrival.kept (b:=7) k l g (afterCost 7 m (last u k C s l a j m) g)) /
    (radix 7:ℚ)^Fintype.card H

theorem collectMask (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask)
    (C : RowCost H) (s : Bool) (a : ℕ) :
    maskKept g u k f l m C ≤ ∑ j,mask g u k f l m C s a j := by
  unfold maskKept mask
  refine collectJoint _ _ _ _ _ _ _ _ fun r t => ?_
  unfold afterCost
  exact shares _ _ _ (nonnegAvg _) (collectLast u k C s l a m g r).le

#print axioms collectMask
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
