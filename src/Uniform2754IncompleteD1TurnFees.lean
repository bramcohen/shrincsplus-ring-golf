import Uniform2754IncompleteD1FeeCap
import Uniform2754IncompleteD1ChildAllowance

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n : ℕ}

def clearFees (F : Fin n → ℕ) (K : Finset (Fin n)) (i : Fin n) :=
  if i ∈ K then 1 else F i

def innerOffset (w : WaitingPair n) (z : TurnCase n) :=
  PairPrice.delta w.prior w.prior z.inner z.parent

def outerOffset (w : WaitingPair n) (z : TurnCase n) :=
  PairPrice.delta w.prior (!w.prior) z.outer z.parent

def innerFee (w : WaitingPair n) (z : TurnCase n) :=
  if innerOffset w z = 0 then 1 else priorFee (innerOffset w z)

def outerFee (w : WaitingPair n) (z : TurnCase n) (reb : Bool) :=
  if reb then 1 else priorFee (outerOffset w z)

def waitingFees (F : Fin n → ℕ) (p : Option (WaitingPair n)) (z : TurnCase n) (reb : Bool) :=
  match p with
  | none => F
  | some w => replaceFee (replaceFee F w.inner (innerFee w z)) w.outer (outerFee w z reb)

def singleFee (discount visit far : Bool) : ℕ :=
  if visit || !far || discount then 1 else 2

def choiceFees (F : Fin n → ℕ) (discount : Bool) : Choice n → Fin n → ℕ
  | .idle => F
  | .single l v f => replaceFee F l (singleFee discount v f)
  | .pair l o => replaceFee (replaceFee F l 1) o 1

def singlePick : Choice n → Option (Fin n)
  | .single l _ _ => some l
  | _ => none

theorem clearCap (F : Fin n → ℕ) (K : Finset (Fin n)) (pos : ∀ i, 1 ≤ F i) :
    fees (clearFees F K) ≤ fees F := by
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) ?_
  intro i _
  exact Nat.cast_le.mpr (by unfold clearFees; split; exact pos _; exact le_rfl)

theorem waitingCap (F : Fin n → ℕ) (p : Option (WaitingPair n)) (z : TurnCase n)
    (reb : Bool) (pos : ∀ i, 1 ≤ F i)
    (diff : ∀ w, p = some w → w.inner ≠ w.outer) :
    fees (waitingFees F p z reb) ≤ fees F * z.fee p reb := by
  cases p with
  | none => simp [waitingFees,TurnCase.fee]
  | some w =>
    have right : 1 ≤ replaceFee F w.inner (innerFee w z) w.outer := by
      rw [replaceFee,if_neg (diff w rfl).symm]
      exact pos _
    have step := (replaceCap _ w.outer (outerFee w z reb) right).trans
      (mul_le_mul_of_nonneg_right (replaceCap F w.inner (innerFee w z) (pos _))
        (Nat.cast_nonneg _))
    rw [mul_assoc,←Nat.cast_mul] at step
    exact step

#print axioms clearCap
#print axioms waitingCap
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
