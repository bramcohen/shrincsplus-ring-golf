import Uniform2752LargeFirstRankVolume

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Donor Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem tape_carrier (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (b : Pool (Option (Fin q)) Ranks) (z : Fin 11) :
    participants k (tapeBucket k r v b) r z =
      carrier (sameSite (bundle45 k v) (Event.path k r) z) := by
  let a := tapeBucket k r v b
  have same (i : ℕ) (hi : i ≤ 4) :
      active k a r z i = sameSite (bundle45 k v) (Event.path k r) z i := by
    ext l
    have mem : l ∈ active k a r z i ↔
        (Event.path k (a l)).site (4*z.val+i) = (Event.path k r).site (4*z.val+i) :=
      mem_filter.trans (and_iff_right (mem_univ _))
    have hp : (bundle45 k v).pos l (4*z.val+i) = (Event.path k (a l)).site (4*z.val+i) :=
      tape_ticket_site k r (v l) (b (some l)) _ (by omega)
    rw [mem,sameSite,mem_filter,and_iff_right (mem_univ _),hp]
  have fresh : freshSet (active k a r z) = freshSet (sameSite (bundle45 k v) (Event.path k r) z) := by
    unfold freshSet
    refine biUnion_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [same (i+1) (by omega),same i (by omega)]
  change carrier (active k a r z) = _
  rw [carrier,carrier,same 0 (by decide),fresh]

theorem slice_injective {H : Type} (S : Fin 11 → Finset (Fin q))
    (b : Pool (Option (Fin q)) Ranks) (E : Pool (Option (Fin q)) Ranks → H)
    (eq : ∀ u v, E u = E v → ∀ z, u none z = v none z ∧
      ∀ l ∈ S z, u (some l) z = v (some l) z) :
    Function.Injective (fun w => E (insertAt (label S) b w)) := by
  intro w w' h
  have same := eq _ _ h
  have e : select (label S) (insertAt (label S) b w) =
      select (label S) (insertAt (label S) b w') := by
    funext z i
    cases i with
    | none => exact (same z).1
    | some l => exact (same z).2 l.val l.property
  rwa [read_insert _ (distinct S),read_insert _ (distinct S)] at e

end Refresh
#print axioms Refresh.tape_carrier
#print axioms Refresh.slice_injective
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
