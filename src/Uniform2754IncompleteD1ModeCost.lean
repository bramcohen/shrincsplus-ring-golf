import Mathlib.Tactic.FieldSimp
import Uniform2754LatePrefixPhysical
import Uniform2754IncompleteD1PairBudget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
  (split : Marks) (a : ℕ)

def modeCost (mode : ℕ) :=
  let m := {split with retired := split.retired ++ s.marks.retired}
  let i := a + m.active.length
  if t == r.last && i != s.center then (0:ℚ) else
    (2:ℚ)^s.center * ((moves r t s i 1 mode).map (reward price r t f s m)).sum *
      4 / modeWeight s.pending (rebate r t s) mode

theorem modePositive (p b : Bool) (m : ℕ) : 0 < (modeWeight p b m : ℚ) := by
  unfold modeWeight
  split_ifs <;> norm_num

theorem modeDecomposition :
    ((List.range (if s.pending then 3 else 1)).map fun m =>
      (modeWeight s.pending (rebate r t s) m : ℚ) / 4 *
        modeCost price r t f s split a m).sum = remaining price r t f s split a := by
  unfold modeCost remaining afterThin
  dsimp only
  split
  · simp
  rw [mul_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  dsimp only [Function.comp_apply]
  have nonzero := (modePositive s.pending (rebate r t s) m).ne'
  field_simp

theorem noPairCost (p : s.pending = false) :
    modeCost price r t f s split a 0 = remaining price r t f s split a := by
  rw [←modeDecomposition,p]
  norm_num [List.range_succ,modeWeight]

theorem pendingCost (p : s.pending = true) (b : Bool) :
    (sumBits fun c => sumBits fun d => sumBits fun e =>
      (PairPrice.charge (rebate r t s) b c d e : ℚ) *
        modeCost price r t f s split a (pairMode b c d)) / 8 =
      remaining price r t f s split a := by
  rw [pair_average,←modeDecomposition,p]
  rfl

#print axioms pendingCost
#print axioms noPairCost
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
