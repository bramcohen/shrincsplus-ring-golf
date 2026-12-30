import Uniform2752LargeFirstBoundaryPlan
import Uniform2752LargeFirstExpanded

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor Contacts.Sieve BoundaryFrame
open Uniform2752InteriorBandTariff
variable {q : ℕ}

/-- Erasing an ordinary payment does not change the projected rank mask. -/
def paidDates (j : ℕ) (M : Fin 11 → Miss) (c : Change) :=
  (ordinaryDates j M).filter (fun s => c ≠ .free s)

theorem paid_cover_dates {p : Tapes (Fin q)} {w : Path} {j z u d : ℕ}
    (M : Fin 11 → Miss) (c : Change)
    (need : ∀ b : Fin 11, ∀ i ∈ M b, request p w j (4*b.val+i.val))
    (center : ∀ b : Fin 11, ∀ i ∈ M b, ∀ l,
      p.pos l (4*b.val+i.val) = w.site (4*b.val+i.val) →
      p.dir l (4*b.val+i.val) = w.dir (4*b.val+i.val))
    (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true) :
    let S := paidDates j M c
    let T := termList K q z u d
    1 ≤ ∑ a ∈ (plans w S j T).filter (fun a => ∀ v ∈ footprint w S a, occupied p v.1 v.2),
      pickCost S K T a := by
  intro S T
  apply simultaneous
  intro s hs
  obtain ⟨live,diff,b,i,mem,eq⟩ := mem_filter.mp (mem_filter.mp hs).1
  subst s
  have req := need b i mem
  have same := center b i mem
  apply paid_cover (mem_range.mp live) diff req same
  intro early after nd no
  exact ordinary_cover early after req same nd no vz book K hu (check _ early after)

end Refresh
namespace Refresh
open Contacts BoundaryFrame Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff

theorem paid_clear {xs : List Arc} {ys : List Marker} {j q : ℕ}
    {w : Path} {p : Tapes (Fin q)} {l : Fin q}
    (e : Enumerated xs) (pos : ∀ a ∈ ys, Contacts.Sieve.Small.inside a) (r : Contacts.Sieve.Small.Pick xs ys)
    (mark : (BoundaryFrame.frame w j).marker p (j+1) (age xs ys r) (coordX xs ys r) l)
    (M : Fin 11 → Miss) (exit : Bool) (T : ℕ → Terms) :
    let S := paidDates j M (selectedChange w j xs exit)
    ∀ m ∈ plans w S j T,
      (j+1+age xs ys r,(p.pos l (j+1+age xs ys r)).val) ∉ footprint w S m := by
  intro S m hm
  refine outside_footprint e pos r mark ?_ exit ?_ hm
  · intro h
    exact (mem_filter.mp (mem_filter.mp h).1).2.1 rfl
  exact fun _ hs => (mem_filter.mp hs).2

end Refresh
namespace Refresh
open Contacts Paths Batch Ordering BoundaryFrame Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def singleRoute (P : Plan q) (k : Fin 3) (j : ℕ) (a : Bucket q) (r : Ticket)
    (xs : List Arc) :=
  routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs (P.len xs) (P.need xs)

theorem singleRoute0 (P : Plan q) (k : Fin 3) (j : ℕ) (a : Bucket q) (r : Ticket)
    (xs : List Arc) : 0 ≤ singleRoute P k j a r xs := by
  unfold singleRoute routePrice
  apply choices_nonneg
  intro ys
  unfold markerPrice assignments
  split
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  · exact le_rfl

def byRoute (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) (K : Consts) (T : ℕ → Terms)
    (exit : List Arc → Bool) : ℚ :=
  if summaryTests k j t a r M then
    ∑ xs ∈ routes with triple xs = b,
      let w := Event.path k r
      let S := paidDates j M (selectedChange w j xs (exit xs))
      ∑ m ∈ (plans w S j T).filter (fun m => ∀ v ∈ footprint w S m,
          occupied (Event.tapes k a) v.1 v.2),
        pickCost S K T m * singleRoute P k j a r xs
  else 0

theorem byRoute_bound (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (exit : List Arc → Bool) (a : Bucket q) (r : Ticket) (v : Slice (Group (participants k a r)) Ranks)
    {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true) :
    relaxed P k j b t a r (projected k a r v) ≤
      byRoute P k j b t a r (projected k a r v) K (termList K q z u d) exit := by
  unfold relaxed
  split
  · next h =>
      have keep : summaryTests k j t a r (projected k a r v) :=
        ⟨h.1,h.2.1,fun l => (h.2.2 l).1⟩
      rw [byRoute,if_pos keep,selected]
      apply sum_le_sum
      intro xs _
      dsimp only
      rw [← sum_mul]
      apply le_mul_of_one_le_left (singleRoute0 P k j a r xs)
      exact paid_cover_dates (p := Event.tapes k a) (w := Event.path k r)
        (j := j) (projected k a r v) _ (fun l => (h.2.2 l).2)
        (projected_follow k a r v) vz book K hu check
  unfold byRoute
  split
  · exact sum_nonneg fun xs _ => sum_nonneg fun m _ => mul_nonneg
      (prod_nonneg fun _ _ => pricePick_nonneg K _ _) (singleRoute0 P k j a r xs)
  exact le_rfl

end Refresh
namespace Refresh
open Start Contacts Paths Batch
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open Contacts.Sieve.Large
variable {q : ℕ} (exit : Ticket → Bucket q → List Arc → Bool)

def routeSchedule (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (K : Consts) (T : ℕ → Terms) (r : Ticket) (a : Bucket q) :=
  avg fun v => byRoute P k j b t a r (projected k a r v) K T (exit r a)

theorem route_fiber (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true) :
    avg (fun r => Start.fiber (unpackTicket k) (Event.owner k r) S (fun a => fee P k e j b t a r)) ≤
      avg (fun r => Start.fiber (unpackTicket k) (Event.owner k r) S
        (routeSchedule exit P k j b t K (termList K q z u d) r)) := by
  refine (fiber_bound P k e j b t S).trans ?_
  refine fiber_order (unpackTicket k) (Event.owner k) S
    (F := integrated P k j b t)
    (G := routeSchedule exit P k j b t K (termList K q z u d)) ?_
  intro r a
  unfold integrated routeSchedule
  exact avg_order fun v => byRoute_bound P k j b t (exit r a) a r v vz book K hu check

end Refresh

#print axioms Refresh.paid_cover_dates
#print axioms Refresh.paid_clear
#print axioms Refresh.byRoute_bound
#print axioms Refresh.route_fiber
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
