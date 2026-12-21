import Uniform2754IncompleteD1RealizedMove
import Uniform2754IncompleteD1BranchRebate
import Uniform2754IncompleteD1FeeCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
variable {q t : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}
variable {u : LateCount.Full.Alive.Prefix.Frame q j.val}
variable (h : LiveFrame k j z t u) (a : TurnCase q) (c : Choice q)
variable {x x' : Ticket} {y y' : Fin q → Ticket} {b b' : Trace q j.val}

def nextFunds (x : Ticket) (y : Fin q → Ticket) (b : Trace q j.val)
    (fee : Fin q → ℕ) (pick : Option (Fin q)) : Funding q :=
  let r := rowFor k q j.val
  let s := u.state.reset r t
  ⟨advanceMask r t ((LateCount.Full.Alive.Prefix.calendar k x y b).helpers t) h.funds.mask,
    h.funds.price * LateCount.Full.Alive.Prefix.multiplier rankPrice r t s (marksFor h.view a)
      (moveFor h.view a h.dates c),fee,writePick h.funds.pick t pick⟩

structure FeeStep (x : Ticket) (y : Fin q → Ticket) (b : Trace q j.val)
    (fee : Fin q → ℕ) (pick : Option (Fin q)) : Prop where
  positive : ∀ i, 1 ≤ fee i
  balance : LateCount.Full.Alive.Prefix.LoadFamily.fees fee * spent h.funds.fee c ≤ LateCount.Full.Alive.Prefix.LoadFamily.fees h.funds.fee * payment h.view a c
  same : ∀ i ∉ busySet h.view ∪ affected c, fee i = h.funds.fee i
  release : ∀ x' y' b', h.requiresMove a c x' y' b' →
    ∀ i ∈ touched k x' y' b' t, i ∉ busy k x' y' b' (t+1) →
      Stored k (dummy x'.1) j.val ((h.successor a c x b).H i) (t+1) (fee i)
        (i ∈ recipients (j:=j) k (x'.1,fun i => (y' i).1,b') (nextFunds h a c x y b fee pick))

theorem successorBudget (p : h.requiresMove a c x y b) {fee : Fin q → ℕ}
    {pick : Option (Fin q)} (step : FeeStep h a c x y b fee pick) :
    let w := nextFunds h a c x y b fee pick
    w.price * (∏ i, (w.fee i : ℚ)) ≤ (h.successor a c x b).factor := by
  have fund := (h.paid x y b p.1.1 p.1.2.1).1
  let r := rowFor k q j.val
  have nn : 0 ≤ LateCount.Full.Alive.Prefix.multiplier rankPrice r t (u.state.reset r t)
      (marksFor h.view a) (moveFor h.view a h.dates c) := by
    unfold LateCount.Full.Alive.Prefix.multiplier
    dsimp only
    split <;> positivity
  exact feeCap (F:=h.funds.fee) fund.budget step.balance
    (spentPos _ fund.positive c) (paymentNN _ _ _) nn ((accrued_nn _ _ _).trans fund.rank.rank.cost)

#print axioms successorBudget
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
