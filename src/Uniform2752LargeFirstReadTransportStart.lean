import Uniform2752LargeFirstReadTransportRows
import Uniform2752LargeFirstReadNeighbor
import Uniform2752LargeSweepOrdinary

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

def wireTarget (w : Path) : Contacts.Sieve.Columns.Target :=
  ⟨w.site,w.dir,w.follows⟩

theorem wire_start (w : Path) (v : Interval) (g : Bool)
    (dest : Reads.target w v g) (lo : 9 ≤ v.start) :
    Contacts.Sieve.Columns.Fanout.initial g ((wireTarget w).start v.start v.src) := by
  unfold Contacts.Sieve.Columns.Fanout.initial Contacts.Sieve.Columns.Target.start
  change (if g then
    512 ≤ ((v.src : ℤ) - 512 * (w.site (v.start-9)).val) % 2049 ∧
    ((v.src : ℤ) - 512 * (w.site (v.start-9)).val) % 2049 ≤ 2048 else
    1024 ≤ ((v.src : ℤ) - 512 * (w.site (v.start-9)).val) % 2049 ∧
    ((v.src : ℤ) - 512 * (w.site (v.start-9)).val) % 2049 ≤ 1536)
  cases g
  · change Donor.normalTarget w v.start v.src at dest
    obtain ⟨a,d,pl,eq,le⟩ := dest
    obtain ⟨z,hz,hi,hit⟩ := Donor.placed_band w a d v.src (v.start-9) pl (by omega) (by omega)
    simp only [Bool.false_eq_true,if_false]
    omega
  · change Donor.distant w v.start v.src at dest
    have far : Donor.distant w (v.start-9+9) v.src := by rwa [Nat.sub_add_cancel lo]
    obtain ⟨z,hz,hi,hit⟩ := Donor.guard_band w (v.start-9) v.src far
    simp only [if_true]
    omega

#print axioms wire_start
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
