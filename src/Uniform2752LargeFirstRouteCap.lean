import Uniform2752LargeFirstPaidLabels
import Uniform2752LargeFirstPlanQuote

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Contacts.Masks Witness PhysicalRanks Paths Batch Donor
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

/-- Transfer an arbitrary nonnegative weight supported on the first
44 directions, retaining the better of the two guard bounds. -/
theorem capped_transfer (k : Fin 3) (r : Ticket)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (dates : ∀ u ∈ A, datedSite (Event.path k r) u)
    (F : Bucket q → ℚ) (G : (Fin q → Tape45 (Event.width k)) → ℚ)
    (left : ∀ a, 0 ≤ F a) (right : ∀ v, 0 ≤ G v)
    (bound : ∀ (a : Bucket q) (v : Fin q → Tape45 (Event.width k)),
      (∀ l, (v l).1 = Event.owner k (a l)) →
      (∀ l i, i ≤ 44 → (paths45 k v l).site i = (Event.path k (a l)).site i) →
      (∀ l i, i < 44 → (paths45 k v l).dir i = (Event.path k (a l)).dir i) →
      F a ≤ G v) :
    avg (fun a => if realizes (Event.tapes k a) A f ∧
        Guard (Event.terminal k ∘ a) (Event.terminal k r) then F a else 0) ≤
      cappedQuote k r A f G := by
  refine le_min ?_ (split_guard k r A f dates F G left right bound)
  let H := fun v : Fin q → Tape45 (Event.width k) =>
    if ∀ u : A, ((paths45 k v (f u)).site u.val.1).val = u.val.2 then G v else 0
  letI : Nonempty Column := ⟨(Columns.unpack k false (r,false)).2.1⟩
  change _ ≤ avg H
  have eq : avg (fun v => avg (fun _ : Fin q → Column => H v)) = avg H :=
    congrArg avg (funext fun v => fixed_column (X := Fin q → Column) (H v))
  refine le_trans ?_ eq.le
  refine Columns.compare k (fun _ => false) _ (fun v _ => H v) ?_
  intro a v _ own pos dir _
  unfold H
  split
  · next h =>
    have hit := carry_labels h.1 dates (fun _ => false) (by simp) (paths45 k v) pos
    rw [if_pos hit]
    exact bound a v own (fun l i hi => pos l i (hi.trans (by decide)))
      (fun l i hi => dir l i (lt_of_lt_of_le hi (by decide)))
  split
  · exact right _
  exact le_rfl

end Refresh
namespace Refresh
open Contacts Paths Batch Start InteriorFold.Bands.Boundary
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def routeWeight (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Contacts.Sieve.Large.Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (x : Fin q → Fin (Event.width k)) (p : Tapes (Fin q)) : ℚ :=
  if centerSet (Event.owner k r) x = S ∧ tapeCounts p (Event.path k r) t ∧
      ∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ) then
    maskRate p (Event.path k r) M * Contacts.Sieve.Small.routePrice (firstFrame k r j) p (j+1) xs (P.len xs) (P.need xs)
  else 0

theorem routeWeight_nonneg (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Contacts.Sieve.Large.Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (x : Fin q → Fin (Event.width k)) (p : Tapes (Fin q)) :
    0 ≤ routeWeight P k j xs t r M S x p := by
  unfold routeWeight
  split
  · refine mul_nonneg (maskRate_nonneg _ _ _) ?_
    unfold Contacts.Sieve.Small.routePrice
    apply choices_nonneg
    intro ys
    unfold Contacts.Sieve.Small.markerPrice Contacts.Sieve.Small.assignments
    split
    · exact sum_nonneg fun _ _ => by split <;> norm_num
    · exact le_rfl
  exact le_rfl

theorem routeWeight_before (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Contacts.Sieve.Large.Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (hj : j < 36)
    (a : Bucket q) (x : Fin q → Fin (Event.width k)) (p : Tapes (Fin q))
    (own : ∀ l, x l = Event.owner k (a l))
    (pos : ∀ l i, i ≤ 44 → p.pos l i = (Event.path k (a l)).site i)
    (dir : ∀ l i, i < 44 → p.dir l i = (Event.path k (a l)).dir i) :
    routeWeight P k j xs t r M S x p =
      routeWeight P k j xs t r M S (Event.owner k ∘ a) (Event.tapes k a) := by
  have eq : x = Event.owner k ∘ a := funext own
  unfold routeWeight
  rw [eq,rate_before k a r pos dir,route_before (firstFrame k r j)
    (p' := Event.tapes k a) hj pos xs (P.len xs) (P.need xs),
    (counts_before k a r t pos).eq,
    (counts_before k a r t (p := Event.tapes k a) (fun _ _ _ => rfl)).eq]

end Refresh
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem route_capped (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (hj : j < 36)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (dates : ∀ u ∈ A, datedSite (Event.path k r) u) :
    avg (fun a => if realizes (Event.tapes k a) A f ∧
        Guard (Event.terminal k ∘ a) (Event.terminal k r) then
        routeWeight P k j xs t r M S (Event.owner k ∘ a) (Event.tapes k a) else 0) ≤
      cappedQuote k r A f (fun v =>
        routeWeight P k j xs t r M S (fun l => (v l).1) (bundle45 k v)) := by
  refine capped_transfer k r A f dates
    (fun a => routeWeight P k j xs t r M S (Event.owner k ∘ a) (Event.tapes k a))
    (fun v => routeWeight P k j xs t r M S (fun l => (v l).1) (bundle45 k v))
    (fun _ => routeWeight_nonneg _ _ _ _ _ _ _ _ _ _)
    (fun _ => routeWeight_nonneg _ _ _ _ _ _ _ _ _ _) ?_
  intro a v own pos dir
  exact (routeWeight_before P k j xs t r M S hj a _ (bundle45 k v) own pos dir).symm.le

end Refresh
namespace Refresh
open Contacts Contacts.Sieve.Large Paths Batch Start InteriorFold.Bands.Boundary
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def oneLabel (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) (K : Consts) (T : ℕ → Terms) : ℚ :=
  if summaryTests k j t a r M then
    let w := Event.path k r
    let D := routeDates w j M xs
    ∑ m ∈ plans w D j T, ∑ f ∈ legalLabels q (footprint w D m),
      if realizes (Event.tapes k a) (footprint w D m) f then
        pickCost D K T m * singleRoute P k j a r xs else 0
  else 0

def oneQuote (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) : ℚ :=
  let D := routeDates (Event.path k r) j M xs
  let w := Event.path k r
  ∑ m ∈ plans w D j T, ∑ f ∈ legalLabels q (footprint w D m),
    pickCost D K T m * cappedQuote k r (footprint w D m) f
      (fun v => routeWeight P k j xs t r M S (fun l => (v l).1) (bundle45 k v))

theorem one_capped (P : Plan q) (k : Fin 3) (j : ℕ) (xs : List Arc) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (hj : j < 36) :
    avg (fun a => if occupiedBy (unpackTicket k) (Event.owner k r) a = S then
        maskRate (Event.tapes k a) (Event.path k r) M * oneLabel P k j xs t a r M K T else 0) ≤
      oneQuote P k j xs t r M S K T := by
  let D := routeDates (Event.path k r) j M xs
  let w := Event.path k r
  refine avg_plan (plans w D j T) (fun m => legalLabels q (footprint w D m))
    (pickCost D K T) (fun m _ => prod_nonneg fun _ _ => pricePick_nonneg _ _ _) _
    (fun m f a => if realizes (Event.tapes k a) (footprint w D m) f ∧
      Guard (Event.terminal k ∘ a) (Event.terminal k r) then
      routeWeight P k j xs t r M S (Event.owner k ∘ a) (Event.tapes k a) else 0)
    (fun m f => cappedQuote k r (footprint w D m) f
      (fun v => routeWeight P k j xs t r M S (fun l => (v l).1) (bundle45 k v))) ?_ ?_
  · intro a
    have eq : occupiedBy (unpackTicket k) (Event.owner k r) a =
        centerSet (Event.owner k r) (Event.owner k ∘ a) := rfl
    unfold oneLabel summaryTests routeWeight
    rw [eq,
      (counts_before k a r t (p := Event.tapes k a) (fun _ _ _ => rfl)).eq]
    have h := flatten_plan (plans w D j T) (fun m => legalLabels q (footprint w D m))
      (pickCost D K T) (fun m => realizes (Event.tapes k a) (footprint w D m))
      (centerSet (Event.owner k r) (Event.owner k ∘ a) = S) (counts k a r t)
      (Guard (Event.terminal k ∘ a) (Event.terminal k r))
      (∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ))
      (maskRate (Event.tapes k a) (Event.path k r) M) (singleRoute P k j a r xs)
    convert h using 1 <;> congr 4
  intro m hm f _
  exact route_capped P k j xs t r M S hj _ f
    (fun _ hu => footprint_date (route_live _ _ _ _) hm hu)

end Refresh
#print axioms Refresh.capped_transfer
#print axioms Refresh.routeWeight_before
#print axioms Refresh.route_capped
#print axioms Refresh.one_capped
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
