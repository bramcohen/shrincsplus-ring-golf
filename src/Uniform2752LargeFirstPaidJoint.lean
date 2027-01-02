import Uniform2752LargeFirstPaidBill
import Uniform2752LargeFirstMeanPlan
import Uniform2752LargeFirstJointPlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts PhysicalRanks Paths Batch BoundaryFrame Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem SameTarget.route_dates {w w' : Path} (h : SameTarget w w')
    {j : ℕ} (hj : j < 36) (M : Fin 11 → Miss) {xs : List Arc} (e : Enumerated xs) :
    routeDates w j M xs = routeDates w' j M xs := by
  have limit := near_limit e
  have same : (fun a : Fin (nearTag xs+1) =>
      withExit w j (nearTag xs) false (j+1+a.val)) =
      (fun a : Fin (nearTag xs+1) =>
      withExit w' j (nearTag xs) false (j+1+a.val)) := by
    funext a
    unfold withExit bit
    rw [h.dir j (by omega),h.dir (j+1+a.val) (by omega)]
  unfold routeDates selectedChange scan
  rw [same]

theorem target_route_weight (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (c : Column) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (x : Fin q → Fin (Event.width k)) (p : Tapes (Fin q)) (hj : j < 36) :
    routeWeight P k j xs t (changeColumn k r c) M S x p =
      routeWeight P k j xs t r M S x p := by
  have h := same_target k r c
  have eq : firstFrame k (changeColumn k r c) j = firstFrame k r j := by
    unfold firstFrame Sibling
    rw [target_pos k r c j (by omega),target_dir k r c j (by omega)]
  unfold routeWeight
  rw [target_owner,h.counts_eq,h.rate_eq,eq]

end Refresh
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def oneMean (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) : ℚ :=
  let D := routeDates (Event.path k r) j M xs
  let w := Event.path k r
  ∑ m ∈ plans w D j T, ∑ f ∈ legalLabels q (footprint w D m),
    pickCost D K T m * meanQuote k r (footprint w D m) f
      (fun v => routeWeight P k j xs t r M S (fun l => (v l).1) (bundle45 k v))

theorem target_one (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (hj : j < 36) (e : Enumerated xs) :
    avg (fun c => oneQuote P k j xs t (changeColumn k r c) M S K T) ≤
      oneMean P k j xs t r M S K T := by
  let D := routeDates (Event.path k r) j M xs
  let w := Event.path k r
  let G := fun v : Fin q → Tape45 (Event.width k) =>
    routeWeight P k j xs t r M S (fun l => (v l).1) (bundle45 k v)
  refine avg_plan (plans w D j T) (fun m => legalLabels q (footprint w D m))
    (pickCost D K T) (fun m _ => prod_nonneg fun _ _ => pricePick_nonneg _ _ _) _
    (fun m f c => cappedQuote k (changeColumn k r c) (footprint w D m) f G)
    (fun m f => meanQuote k r (footprint w D m) f G) ?_
    (fun _ _ _ _ => mean_le _ _ _ _ _)
  intro c
  have h := same_target k r c
  have bounds : ∀ s ∈ D, s < 44 := route_live _ _ _ _
  unfold oneQuote
  dsimp only
  rw [h.route_dates hj M e,h.plans_eq]
  refine sum_congr rfl fun m _ => ?_
  rw [h.footprint_eq bounds m]
  have same : (fun v : Fin q → Tape45 (Event.width k) =>
      routeWeight P k j xs t (changeColumn k r c) M S (fun l => (v l).1) (bundle45 k v)) = G :=
    funext fun v => target_route_weight P k j xs t r c M S _ _ hj
  rw [same]

end Refresh
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def routeMean (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :=
  ∑ xs ∈ routes with triple xs = b, oneMean P k j xs t r M S K T

theorem target_paid (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (hj : j < 36) :
    avg (fun c => routeQuote P k j b t (changeColumn k r c) M S K T) ≤
      routeMean P k j b t r M S K T := by
  unfold avg routeQuote routeMean
  rw [sum_comm,sum_div]
  refine sum_le_sum fun xs mem => ?_
  have e : Enumerated xs := (mem_filter.mp (mem_filter.mp mem).1).2
  exact target_one P k j xs t r M S K T hj e

end Refresh
namespace Tariff
open Contacts Paths Batch Refresh
open Uniform2752InteriorBandTariff

def paidMean {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) : ℚ :=
  avg fun r => (∑ M, routeMean P k j b t r M S K T) * ((Event.width k ^ q : ℕ) : ℚ)

theorem paid_le_mean {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (hj : j < 36) :
    paidBill P k j b t S K T ≤ paidMean P k j b t S K T := by
  unfold paidBill paidMean
  rw [target_average k]
  apply avg_order
  intro r
  exact avg_mul_sum (fun c M => routeQuote P k j b t (changeColumn k r c) M S K T)
    (fun M => routeMean P k j b t r M S K T) _ (by positivity)
    (fun M => target_paid P k j b t r M S K T hj)

end Tariff
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
