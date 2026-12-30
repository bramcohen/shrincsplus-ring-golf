import Uniform2752LargeFirstRequests

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh
open Contacts Paths Batch MiddleBand Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def counts (k : Fin 3) (a : Bucket q) (r : Ticket) (t : Timeline) :=
  ∀ z : Fin 11, (t.state z.castSucc).1.val = (SweepMatrix.active k a r z 0).card ∧
    (t.state z.succ).1.val = (SweepMatrix.active k a r z 4).card ∧
    (t.arrivals z).val = (freshSet (SweepMatrix.active k a r z)).card

theorem original_counts (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ)
    (h : allowed (MiddleBand.physical k q) a r) :
    counts k a r (tapeRecord k a r j) := by
  have cnt (x : Fin 12) : ((tapeRecord k a r j).state x).1.val = boundaryCount k a r x :=
    Nat.mod_eq_of_lt (boundary_limit k a r h x)
  intro z
  have bound : arrivals11 (MiddleBand.physical k q) a r z < 15 :=
    lt_of_not_ge fun bad => h (.inr (.inr (.inr ⟨z,bad⟩)))
  have arr : ((tapeRecord k a r j).arrivals z).val =
      arrivals11 (MiddleBand.physical k q) a r z := Nat.mod_eq_of_lt bound
  rw [cnt,cnt,arr,boundary_start,boundary_end,incoming_eq,following_eq,arrivals11_eq]
  exact ⟨rfl,rfl,rfl⟩

theorem rerank_counts (k : Fin 3) (a : Bucket q) (r : Ticket) (t : Timeline)
    (v : Pool (Option (Fin q)) Ranks)
    (h : counts k (helpers k a v) (rerank k r (v none)) t) :
    counts k a r t := by
  intro z
  have e := h z
  have same (i : ℕ) (hi : i ≤ 4) :
      SweepMatrix.active k (helpers k a v) (rerank k r (v none)) z i = SweepMatrix.active k a r z i :=
    active_rerank k a r z v i hi
  have hs : freshSet (SweepMatrix.active k (helpers k a v) (rerank k r (v none)) z) =
      freshSet (SweepMatrix.active k a r z) := by
    unfold freshSet
    apply biUnion_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [same (i+1) (by omega),same i (by omega)]
  rw [same 0 (by decide),same 4 le_rfl,hs] at e
  exact e

end Refresh

namespace Refresh
open Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem selected0 (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (a : Bucket q) (r : Ticket) :
    0 ≤ selected P k j b a r := by
  apply sum_nonneg
  intro xs _
  unfold routePrice
  apply choices_nonneg
  intro ys
  unfold markerPrice assignments
  split
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  · exact le_rfl

def relaxed (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) : ℚ :=
  if counts k a r t ∧ tests k j t a r M then selected P k j b a r else 0

theorem fee_upper (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (v : Pool (Option (Fin q)) Ranks) :
    Start.fee P k e j b t (helpers k a v) (rerank k r (v none)) ≤
      relaxed P k j b t a r (projected k a r (select (label (participants k a r)) v)) := by
  unfold Start.fee relaxed
  split
  · next h =>
    have ok : MiddleBand.allowed (MiddleBand.physical k q) (helpers k a v)
        (rerank k r (v none)) := h.1.2.1
    have hcnt := original_counts k _ _ j ok
    rw [h.2] at hcnt
    rw [if_pos ⟨rerank_counts k a r t v hcnt,rerank_tests k a r j t v h.1.1 h.2⟩,
      selected_fixed]
  · split
    · exact selected0 ..
    · exact le_rfl

end Refresh

#print axioms Refresh.original_counts
#print axioms Refresh.rerank_counts
#print axioms Refresh.fee_upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
