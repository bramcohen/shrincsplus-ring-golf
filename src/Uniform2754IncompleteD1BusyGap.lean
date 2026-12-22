import Uniform2754IncompleteD1PaidOffset
import Uniform2754IncompleteD1SingleChild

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
variable {e : Frame.Exposure k t u} {z : TurnCase n} {F : Fin n → ℕ}

theorem pairFeeGap {w : WaitingPair n}
    (wait : e.waiting = some w) (mem : i ∈ pairSet e.waiting)
    (left : gap k x (y w.inner) (t+1) = innerOffset w z)
    (right : gap k x (y w.outer) (t+1) = outerOffset w z)
    (nz : gap k x (y i) (t+1) ≠ 0) :
    coversGap (baseFees e z F i) (turnDiscount e) (award e.waiting c) i
      (gap k x (y i) (t+1)) := by
  have ne := (e.pending w wait).1
  rw [baseFees,wait,waitingFees,award]
  rw [wait] at mem
  simp only [pairSet,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · rw [left] at nz ⊢
    exact .inl (by rw [replaceFee,if_neg ne,replaceFee,if_pos rfl,innerFee,if_neg nz])
  rw [right,replaceFee,if_pos rfl,outerFee]
  split
  · rename_i yes
    exact .inr ⟨rfl,yes,rfl,(PairPrice.offsets w.prior z.parent z.inner z.outer).2.2.1⟩
  exact .inl rfl

theorem busyGap (F : Fin n → ℕ) (legal : Legal k x y b)
    (act : e.activeSet = active k x y b t) (wait : e.waiting = waitingAt x b t)
    (eq : realized e.activeSet e.waiting x y t = z) (m : matchesChoice k t x y b c)
    (mem : i ∈ busy k x y b t) (nz : gap k x (y i) (t+1) ≠ 0) :
    coversGap (updatedFees e z c F i) (turnDiscount e) (award e.waiting c) i
      (gap k x (y i) (t+1)) := by
  have off : i ∉ affected c :=
    fun h => legal.inactive ((chosenLane legal m).2.2 h) mem
  rw [updatedFees,choiceOff _ _ off]
  rcases mem_union.mp mem with activeMem|pending
  · have outside : i ∉ pairSet e.waiting := by
      rw [wait,waitingSet]
      exact disjoint_left.mp (busy_disjoint legal t) activeMem
    refine .inl ?_
    rw [baseFees,waitingOff _ _ _ outside,clearFees,act,if_pos activeMem,activeSmall activeMem nz]
  have hit : i ∈ pairSet e.waiting := by rw [wait,waitingSet]; exact pending
  cases h : e.waiting with
  | none => simp [h,pairSet] at hit
  | some w =>
    rw [act,h] at eq
    have both := waitingGap legal (wait.symm.trans h) eq
    rw [←h]
    exact pairFeeGap h hit both.1 both.2 nz

#print axioms busyGap
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
