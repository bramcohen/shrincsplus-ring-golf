import Uniform2754IncompleteD1Available
import Uniform2754IncompleteD1EmptyTurn

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}
variable (e : Frame.Exposure k t u) (z : TurnCase n)

def busySet := e.activeSet ∪ pairSet e.waiting

def marksFor := splitAt e.mask z.kept e.marked u.state.marks

def turnScale :=
  u.factor * weight (parentTurn u.P t z.parent) (z.lanes e.waiting u.H e.activeSet t) *
    z.fee e.waiting (rebate (rowFor k n j) t (u.state.reset (rowFor k n j) t))

def requirement (q : Tariff n j) (a : Choice n) : Demand n j :=
  fun x y tr => caseDemand e q z x y tr ∧ matchesChoice k t x y tr a

def accepted (q : Tariff n j) (d : Fin n → ℕ) :=
  available (requirement e z q) z.kept.card (z.mode e.waiting) (rowFor k n j) t
    (u.state.reset (rowFor k n j) t) (busySet e) d

theorem turnScaleNN (nn : 0 ≤ u.factor) : 0 ≤ turnScale e z :=
  mul_nonneg (mul_nonneg nn (mul_nonneg (probNN _) (probNN _))) (turnFeeNN _ _ _)

theorem marksFor_eq :
    let m := turnMarks e z
    let s := u.state.reset (rowFor k n j) t
    marksFor e z = {m with retired := m.retired ++ s.marks.retired} := by
  have same : (u.state.reset (rowFor k n j) t).marks = u.state.marks := by
    unfold State.reset
    split <;> rfl
  dsimp only
  rw [same]
  rfl

theorem caseScale (price : Price) (f : State → ℚ) :
    let s := u.state.reset (rowFor k n j) t
    caseBudget e price z f =
      turnScale e z * modeCost price (rowFor k n j) t f s (turnMarks e z)
        (z.kept \ e.marked.toFinset).card (z.mode e.waiting) := by
  simp only [caseBudget,branchCost,TurnCase.cost,turnScale,turnMarks,mul_assoc]

#print axioms caseScale
#print axioms marksFor_eq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
