import Uniform2752LargeFirstPaidColumn
import Uniform2752LargeFirstJointPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def onePrior (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (v : Fin q → Tape45 (Event.width k)) :=
  routeWeight P k j xs t r M S (fun l => (v l).1) (bundle45 k v)

def oneMass (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) : ℚ :=
  let D := routeDates (Event.path k r) j M xs
  let w := Event.path k r
  ∑ m ∈ plans w D j T, pickCost D K T m *
    ∑ f ∈ legalLabels q (footprint w D m),
      assigned k (footprint w D m) f (onePrior P k j xs t r M S) v

theorem joint_one (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :
    oneMean P k j xs t r M S K T ≤
      cappedBill (finalSites k) ((Event.path k r).site 44) (oneMass P k j xs t r M S K T) := by
  let D := routeDates (Event.path k r) j M xs
  let w := Event.path k r
  let G := onePrior P k j xs t r M S
  let A := fun m : D → Pick => footprint w D m
  unfold oneMean
  dsimp only
  simp only [← mul_sum]
  refine joint_bill (finalSites k) (w.site 44) (plans w D j T) (pickCost D K T)
    (fun m v => ∑ f ∈ legalLabels q (A m), assigned k (A m) f G v)
    (fun m => ∑ f ∈ legalLabels q (A m), meanQuote k r (A m) f G)
    (fun m _ => prod_nonneg fun _ _ => pricePick_nonneg _ _ _) ?_
  intro m _
  refine joint_unit _ _ (legalLabels q (A m)) (fun f => assigned k (A m) f G)
    (fun f => meanQuote k r (A m) f G) ?_
  intro f _
  unfold meanQuote
  rw [as_columns]
  exact le_rfl

def paidMass (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :=
  ∑ M, ∑ xs ∈ routes with triple xs = b, oneMass P k j xs t r M S K T v

theorem joint_paid (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :
    (∑ M, routeMean P k j b t r M S K T) ≤
      cappedBill (finalSites k) ((Event.path k r).site 44) (paidMass P k j b t r S K T) := by
  let D := routes.filter fun xs => triple xs = b
  refine joint_unit _ _ univ (fun M v => ∑ xs ∈ D, oneMass P k j xs t r M S K T v)
    _ (fun M _ => ?_)
  exact joint_unit _ _ D (fun xs => oneMass P k j xs t r M S K T) _
    (fun xs _ => joint_one P k j xs t r M S K T)

theorem one_count (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (v : Fin q → Tape45 (Event.width k)) (paid : onePrior P k j xs t r M S v ≠ 0) :
    (atCenter (finalSites k v) ((Event.path k r).site 44)).card =
      (t.state (Fin.last 11)).1.val := by
  unfold onePrior routeWeight at paid
  split at paid
  · next h => exact (h.2.1 (Fin.last 10)).2.1.symm
  exact (paid rfl).elim

theorem paid_nonneg (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) :
    0 ≤ paidMass P k j b t r S K T v := by
  unfold paidMass oneMass
  dsimp only
  refine sum_nonneg fun M _ => sum_nonneg fun xs _ => sum_nonneg fun m _ => mul_nonneg ?_ (sum_nonneg fun f _ => ?_)
  · exact prod_nonneg fun _ _ => pricePick_nonneg _ _ _
  unfold assigned
  split
  · exact routeWeight_nonneg _ _ _ _ _ _ _ _ _ _
  exact le_rfl

theorem paid_count (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (v : Fin q → Tape45 (Event.width k)) (paid : paidMass P k j b t r S K T v ≠ 0) :
    (atCenter (finalSites k v) ((Event.path k r).site 44)).card =
      (t.state (Fin.last 11)).1.val := by
  by_contra bad
  have no (M : Fin 11 → Miss) (xs : List Arc) : onePrior P k j xs t r M S v = 0 :=
    Classical.byContradiction fun h => bad (one_count P k j xs t r M S v h)
  apply paid
  simp only [paidMass,oneMass,assigned,no,ite_self,sum_const_zero,mul_zero]

end Refresh
#print axioms Refresh.joint_paid
#print axioms Refresh.paid_nonneg
#print axioms Refresh.paid_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
