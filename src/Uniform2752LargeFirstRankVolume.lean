import Uniform2752LargeFirstTapeRecords
import Uniform2752LargeFirstRouteHorizon

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Ordering MiddleBand Donor
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def rankVolume (t : Timeline) : ℕ :=
  ∏ z : Fin 11, Paths.radix z.val ^
    ((t.state z.castSucc).1.val + (t.arrivals z).val + 1)

theorem tape_rank_sum (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (b : Pool (Option (Fin q)) Ranks) (t : Timeline)
    (ht : tapeCounts (bundle45 k v) (Event.path k r) t)
    (F : Vector11 → (Fin 11 → Miss) → ℚ) :
    let S := participants k (tapeBucket k r v b) r
    let M := tapeMask (bundle45 k v) (Event.path k r)
    (∑ u, F (u none) (M u)) * (rankVolume t : ℚ) =
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ w : Slice (Group S) Ranks, F (fun z => w z none) (M (insertAt (label S) b w)) := by
  intro S M
  let a := tapeBucket k r v b
  have hp (l : Fin q) (i : ℕ) (hi : i ≤ 44) :
      (bundle45 k v).pos l i = (Event.path k (a l)).site i :=
    tape_ticket_site k r (v l) (b (some l)) i (by omega)
  have cnt := (counts_before k a r t hp).mp ht
  have vol : rankVolume t = ∏ z : Fin 11, Paths.radix z.val ^
      (incoming (MiddleBand.physical k q) a r z + arrivals11 (MiddleBand.physical k q) a r z + 1) := by
    refine prod_congr rfl fun z _ => ?_
    rw [incoming_eq,arrivals11_eq,(cnt z).1,(cnt z).2.2]
    rfl
  have mask (u : Pool (Option (Fin q)) Ranks) :
      M u = projected k a r (select (label S) u) :=
    mask_before k a r u hp (fun l i hi => tape_ticket_dir k r (v l) (b (some l)) i (by omega))
  have liftMask (w : Slice (Group S) Ranks) :
      M (insertAt (label S) b w) = projected k a r w := by
    rw [mask,read_insert _ (distinct S)]
  simp only [vol,liftMask]
  conv_lhs => arg 1; arg 2; ext u; rw [mask]
  exact rank_average k a r (fun w => F (fun z => w z none) (projected k a r w))

end Refresh
#print axioms Refresh.tape_rank_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
