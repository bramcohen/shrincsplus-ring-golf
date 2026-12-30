import Uniform2752LargeFirstPaidBill
import Uniform2752LargeFirstMeanPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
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
#print axioms Refresh.SameTarget.route_dates
#print axioms Refresh.target_one
#print axioms Refresh.target_paid
#print axioms Tariff.paid_le_mean
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
