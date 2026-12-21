import Uniform2754IncompleteD1BusyGap
import Uniform2754LatePrefixOffset

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x : Ticket}
variable {y : Fin n → Ticket} {b : Trace n j} {i : Fin n} {c : Choice n}
variable {e : Frame.Exposure k t u} {z : TurnCase n} {H : Ticket → Prop}

theorem releasedGap (F : Fin n → ℕ) (legal : Legal k x y b)
    (act : e.activeSet = active k x y b t) (wait : e.waiting = waitingAt x b t)
    (eq : realized e.activeSet e.waiting x y t = z) (m : matchesChoice k t x y b c)
    (mem : i ∈ touched k x y b t) (off : i ∉ busy k x y b (t+1))
    (fixed : FixedAt k (t+1) H) (hit : H (y i)) :
    let d := gap k x (y i) (t+1)
    Release k (Event.path k x) (t+1) H d ∧
    coversGap (updatedFees e z c F i) (turnDiscount e) (award e.waiting c) i d := by
  obtain ⟨small,site⟩ := touched_gap legal mem
  have nz : gap k x (y i) (t+1) ≠ 0 := by
    intro h
    exact off (mem_union.mpr (.inl (active_next.mpr ⟨mem,(centered_lift small site).mpr h⟩)))
  refine ⟨fixed.release hit nz small site,?_⟩
  rcases mem_union.mp mem with busyMem|single
  · exact busyGap F legal act wait eq m busyMem nz
  exact singleGap F m single nz

#print axioms releasedGap
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
