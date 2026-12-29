import Uniform2752LargeFirstMaskAverage

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Start InteriorFold.Bands.Boundary
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def frontWeight (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (x : Fin q → Fin (Event.width k)) (p : Tapes (Fin q)) : ℚ :=
  if centerSet (Event.owner k r) x = S ∧ tapeCounts p (Event.path k r) t ∧
      ∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ) then
    maskRate p (Event.path k r) M * selectedTapes P k j b p r
  else 0

theorem frontWeight_nonneg (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q))
    (x : Fin q → Fin (Event.width k)) (p : Tapes (Fin q)) :
    0 ≤ frontWeight P k j b t r M S x p := by
  unfold frontWeight
  split
  · refine mul_nonneg (maskRate_nonneg _ _ _) ?_
    apply sum_nonneg
    intro xs _
    unfold Contacts.Sieve.Small.routePrice
    apply choices_nonneg
    intro ys
    unfold Contacts.Sieve.Small.markerPrice Contacts.Sieve.Small.assignments
    split
    · exact sum_nonneg fun _ _ => by split <;> norm_num
    · exact le_rfl
  exact le_rfl

theorem weight_before (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (hj : j < 36)
    (a : Bucket q) (x : Fin q → Fin (Event.width k)) (p : Tapes (Fin q))
    (own : ∀ l, x l = Event.owner k (a l))
    (pos : ∀ l i, i ≤ 44 → p.pos l i = (Event.path k (a l)).site i)
    (dir : ∀ l i, i < 44 → p.dir l i = (Event.path k (a l)).dir i) :
    frontWeight P k j b t r M S x p =
      frontWeight P k j b t r M S (Event.owner k ∘ a) (Event.tapes k a) := by
  have eq : x = Event.owner k ∘ a := funext own
  unfold frontWeight
  rw [eq,rate_before k a r pos dir,selected_before P k b a r hj pos,
    selected_before P k b a r (p := Event.tapes k a) hj (fun _ _ _ => rfl),
    (counts_before k a r t pos).eq,
    (counts_before k a r t (p := Event.tapes k a) (fun _ _ _ => rfl)).eq]

end Refresh
namespace Refresh
open Contacts Contacts.Masks Witness PhysicalRanks Paths Batch Donor
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def bundle45 (k : Fin 3) (v : Fin q → Tape45 (Event.width k)) : Tapes (Fin q) where
  pos l := (paths45 k v l).site
  dir l := (paths45 k v l).dir
  follows l := (paths45 k v l).follows

def guardQuote (k : Fin 3) (r : Ticket) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) : ℚ :=
  ∑ n : Fin 5, (∑ g : Fin n.val → Fin q,
    avg (fun v => avg (fun c => if
      (∀ u : A, ((paths45 k v (f u)).site u.val.1).val = u.val.2) ∧
      Witness.covers (fun l => supplies (columns45 k v c l) (Event.terminal k r))
        (home (columns45 k v c) (Event.terminal k r)) g then G v else 0))) /
    (n.val.factorial : ℚ)

theorem front_split (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (hj : j < 36)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (dates : ∀ u ∈ A, datedSite (Event.path k r) u) :
    avg (fun a => if realizes (Event.tapes k a) A f ∧
        Guard (Event.terminal k ∘ a) (Event.terminal k r) then
        frontWeight P k j b t r M S (Event.owner k ∘ a) (Event.tapes k a) else 0) ≤
      guardQuote k r A f (fun v =>
        frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v)) := by
  refine split_guard k r A f dates
    (fun a => frontWeight P k j b t r M S (Event.owner k ∘ a) (Event.tapes k a))
    (fun v => frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v))
    (fun _ => frontWeight_nonneg _ _ _ _ _ _ _ _ _ _)
    (fun _ => frontWeight_nonneg _ _ _ _ _ _ _ _ _ _) ?_
  intro a v own pos dir
  exact (weight_before P k j b t r M S hj a _ (bundle45 k v) own pos dir).symm.le

end Refresh
#print axioms Refresh.frontWeight_nonneg
#print axioms Refresh.weight_before
#print axioms Refresh.front_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
