import Uniform2754OrderedOwnerTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Survival
variable {p : Fin 44} {d g l : ℕ}

variable {H : Ticket → Prop} {i : ℕ}





open Reentry.Partial.Flex

theorem terminalInput {H : Ticket → Prop}
    (p : Fin 44) (k : Fin 3) (x : Ticket)
    (h : pattern p.val d (len g d) x) (le : d ≤ g) (small : g ≤ 8)
    (lo : p.val+1 ≤ 36) (cross : 36 ≤ p.val+1+d)
    (free : Exposed k (p.val+1+g) H) :
    Input (carry k x p g) (Event.path k x) (batchOf H) .centered
      (fun _ => ((batchOf H).card:ℚ) * 2^(len (p.val+1+g-36) (p.val+1+d-36))) := by
  have tr (y : Ticket) := terminalTrace p k x y h le lo cross
  rcases le.eq_or_lt with eq|lt
  · subst d
    rw [show len (p.val+1+g-36) (p.val+1+g-36)=p.val+1+g-36 by unfold len;omega]
    exact carryInput cross (by omega) free (fun y _ => (tr y).1)
  exact Stopping.early_input (by omega) (by omega) (fun y _ => (tr y).1) (fun y _ => (tr y).2)

theorem timeCredit (p : Fin 44) (lo : p.val+1 ≤ 36) (cross : 36 ≤ p.val+1+d)
    (le : d ≤ g) (M : ℚ) :
    (M * 2^(len (p.val+1+g-36) (p.val+1+d-36))) / 2^(len g d) =
      M / 2^(36-(p.val+1)) := by
  have split : len g d = len (p.val+1+g-36) (p.val+1+d-36) + (36-(p.val+1)) := by
    unfold len;omega
  rw [split,pow_add]
  field_simp
#print axioms terminalInput
#print axioms timeCredit
end Survival
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
