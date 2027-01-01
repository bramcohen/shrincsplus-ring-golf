import HeavyLogCharges2752
import HeavyCarryRecords2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

namespace Visits
open Donor

variable (W : Finset (Tape k)) (a : Tape k)

def sameAt (t : ℕ) := ∀ u ∈ W, (path k u).site t = (path k a).site t

theorem release_site (ha : a ∈ W) {lo hi : ℕ} (le : lo ≤ hi)
    (start : sameAt k W a lo) (bits : fixed k lo hi W) : sameAt k W a hi := by
  have run (t : ℕ) (h : lo ≤ t) (ht : t ≤ hi) : sameAt k W a t := by
    induction t, h using Nat.le_induction with
    | base => exact start
    | succ t h ih =>
      intro u hu
      rw [Path.follows,Path.follows,ih (by omega) u hu,bits u hu a ha t h (by omega)]
  exact run hi le le_rfl

theorem at_zero (x : Core k) (S : Finset (Fin q)) (i : Fin q)
    (hi : i ∈ S) (ha : a ∈ W) (sub : W ⊆ supportSet k x S i) : sameAt k W a 0 := by
  intro u hu
  have eu := (mem_filter.mp (sub hu)).2.mpr hi
  have ea := (mem_filter.mp (sub ha)).2.mpr hi
  apply Fin.ext
  exact congrArg Fin.val (eu.trans ea.symm)

structure Interval (tested : Bool) (lo hi : ℕ) : Prop where
  le : lo ≤ hi
  horizon : hi ≤ tapeHorizon tested
  site : sameAt k W a lo
  bits : fixed k lo hi W

theorem finish {tested : Bool} {lo hi : ℕ} (ha : a ∈ W)
    (ok : Interval k W a tested lo hi) : sameAt k W a hi :=
  release_site k W a ha ok.le ok.site ok.bits
end Visits

end Target.Owners

#print axioms Target.Owners.Visits.release_site
#print axioms Target.Owners.Visits.at_zero
#print axioms Target.Owners.Visits.finish
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
