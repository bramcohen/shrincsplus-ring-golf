import Uniform2754OrderedTranslation
import Uniform2754HighSourceJointFuture
import Uniform2754HighSourceExposure

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Return
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open PhysicalRanks
variable (k l : Fin 3) (y : Ticket) {n : ℕ}

def originDelta := (Event.path l y).site 36 - (Event.path k y).site 36

theorem path_move (t : ℕ) (lo : 36 ≤ t) :
    (Event.path l y).site t =
      offset36 (originDelta k l y) t + (Event.path k y).site t := by
  induction t,lo using Nat.le_induction with
  | base =>
    change (Event.path l y).site 36 = originDelta k l y + (Event.path k y).site 36
    rw [originDelta,sub_add_cancel]
  | succ t lo ih =>
    rw [Path.follows,Path.follows,ih,stepAdd,next_offset _ t lo]
    rfl

theorem sibling_move (t : ℕ) (lo : 36 ≤ t) :
    Sibling (Event.path l y) t =
      offset36 (originDelta k l y) (t+1) + Sibling (Event.path k y) t := by
  unfold Sibling
  rw [path_move k l y t lo,stepAdd,next_offset _ t lo]
  rfl

theorem end_move :
    Event.terminal l y = liftBy (offset36 (originDelta k l y) 44) (Event.terminal k y) := by
  unfold Event.terminal endAt liftBy
  rw [path_move k l y 44 (by decide)]
  rfl

theorem suffix_move (z : Fin n → Site) (b : Bucket n) :
    suffix36 l y (replay (fun i => originDelta k l y + z i) b) ↔
      suffix36 k y (replay z b) := by
  unfold suffix36
  rw [end_move k l y,guard_move]
  refine and_congr Iff.rfl ?_
  apply forall_congr'
  intro t
  apply forall_congr'
  intro lo
  rw [sibling_move k l y t.val lo,join_move _ _ _ _ _ _ (by omega) (by omega)]
  refine or_congr Iff.rfl ?_
  apply exists_congr
  intro i
  rw [replay_move _ _ _ _ (by omega),stepAdd,next_offset _ t.val lo,add_right_inj]
  rfl

theorem terminal_same (n : ℕ) :
    terminalRate (suffix36 (n:=n) k) y = terminalRate (suffix36 (n:=n) l) y := by
  let e := Equiv.addLeft (fun _ : Fin n => originDelta k l y)
  unfold terminalRate
  conv_rhs => rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro z _
  have eq : (fun b : Bucket n => suffix36 l y (replay (e z) b)) =
      (fun b : Bucket n => suffix36 k y (replay z b)) := by
    funext b
    exact propext (suffix_move k l y z b)
  exact congrArg (fun P => (1/2048:ℚ)^n * probability P) eq.symm

#print axioms terminal_same
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews

namespace Uniform2754.PriceBridge.OrderedReserve
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews

def OneTerminal := avg (terminalRate (suffix36 (n:=77) 0)) ≤ 1/2^25

theorem last_of_one (h : OneTerminal) : LastEight := by
  apply last_of_77
  intro k
  rw [funext (fun y => terminal_same k 0 y 77)]
  exact h

#print axioms last_of_one
end Uniform2754.PriceBridge.OrderedReserve
