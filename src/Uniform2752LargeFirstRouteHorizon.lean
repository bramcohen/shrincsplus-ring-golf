import Uniform2752LargeFirstGuardAverage

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
open Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
variable {q j : ℕ}

theorem marker_before (f : FrameOf) {p p' : Tapes (Fin q)}
    (hj : j < 36) (h : ∀ l i, i ≤ 44 → p.pos l i = p'.pos l i)
    (i : ℕ) (hi : i ≤ 8) (x : ℤ) (l : Fin q) :
    f.marker p (j+1) i x l = f.marker p' (j+1) i x l := by
  unfold FrameOf.marker
  rw [h l (j+1+i) (by omega)]

theorem route_before (f : FrameOf) {p p' : Tapes (Fin q)}
    (hj : j < 36) (h : ∀ l i, i ≤ 44 → p.pos l i = p'.pos l i)
    (xs : List Arc) (n c : ℕ) :
    routePrice f p (j+1) xs n c = routePrice f p' (j+1) xs n c := by
  have occ : Contacts.Sieve.Small.occupied f p (j+1) = Contacts.Sieve.Small.occupied f p' (j+1) := by
    ext x
    simp only [Contacts.Sieve.Small.occupied,mem_filter,mem_univ,true_and]
    exact exists_congr fun l => Iff.of_eq (marker_before f hj h _ (by omega) _ l)
  have cost : markerPrice f p (j+1) xs = markerPrice f p' (j+1) xs := by
    funext ys
    apply congrArg (assignments (q := q) xs ys)
    funext i l
    apply marker_before f hj h
    cases i <;> simp only [age] <;> omega
  unfold routePrice
  rw [occ,cost]

def selectedTapes (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool)
    (p : Tapes (Fin q)) (r : Ticket) : ℚ :=
  ∑ xs ∈ routes with triple xs = b,
    routePrice (firstFrame k r j) p (j+1) xs (P.len xs) (P.need xs)

theorem selected_before (P : Plan q) (k : Fin 3) (b : Bool) (a : Bucket q) (r : Ticket)
    {p : Tapes (Fin q)} (hj : j < 36)
    (h : ∀ l i, i ≤ 44 → p.pos l i = (Event.path k (a l)).site i) :
    selectedTapes P k j b p r = selected P k j b a r := by
  refine sum_congr rfl fun xs _ => ?_
  exact route_before _ (p' := Event.tapes k a) hj h _ _ _
namespace Refresh
open Contacts Paths Batch MiddleBand Ordering

def sameSite (p : Tapes (Fin q)) (w : Path) (z : Fin 11) (i : ℕ) :=
  univ.filter fun l => p.pos l (4*z.val+i) = w.site (4*z.val+i)

def tapeCounts (p : Tapes (Fin q)) (w : Path) (t : Timeline) :=
  ∀ z : Fin 11, (t.state z.castSucc).1.val = (sameSite p w z 0).card ∧
    (t.state z.succ).1.val = (sameSite p w z 4).card ∧
    (t.arrivals z).val = (freshSet (sameSite p w z)).card

theorem counts_before (k : Fin 3) (a : Bucket q) (r : Ticket) (t : Timeline)
    {p : Tapes (Fin q)} (h : ∀ l i, i ≤ 44 → p.pos l i = (Event.path k (a l)).site i) :
    tapeCounts p (Event.path k r) t ↔ counts k a r t := by
  apply forall_congr'
  intro z
  have same (i : ℕ) (hi : i ≤ 4) :
      sameSite p (Event.path k r) z i = SweepMatrix.active k a r z i := by
    ext l
    have mem : l ∈ SweepMatrix.active k a r z i ↔
        (Event.path k (a l)).site (4*z.val+i) = (Event.path k r).site (4*z.val+i) :=
      mem_filter.trans (and_iff_right (mem_univ _))
    rw [mem,sameSite,mem_filter,and_iff_right (mem_univ _),h l _ (by omega)]
  have hs : freshSet (sameSite p (Event.path k r) z) = freshSet (SweepMatrix.active k a r z) := by
    unfold freshSet
    apply biUnion_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [same (i+1) (by omega),same i (by omega)]
  rw [same 0 (by decide),same 4 le_rfl,hs]

end Refresh
#print axioms route_before
#print axioms selected_before
#print axioms Refresh.counts_before
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
