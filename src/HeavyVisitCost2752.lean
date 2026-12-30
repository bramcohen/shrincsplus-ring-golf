import HeavyVisitRelease2752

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

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {E : X → X → Prop}
  {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X} {F : Finset (Fin n → Fin q)}
  (u : Log.Budget E b e R A F) (f : Fin n → Fin q) (i : Fin q)
  (tested : Bool) (W : Finset (Tape k)) (a : Tape k) (release : Fin n → ℕ)

def extra (w : Fin n) :=
  let s := Log.pre w.val f
  u.exits w s (f w) + (Log.recent u.request w s (f w)).elim 0 (u.edge w)

theorem amount_eq (w : Fin n) :
    u.amount f w = labelBudget u.width (u.date w) + extra u f w := by
  unfold Log.Budget.amount Log.Budget.full extra
  exact add_assoc ..

theorem fresh (w : Fin n) : labelBudget u.width (u.date w) ≤ u.amount f w := by
  rw [amount_eq]
  apply le_add_of_nonneg_right
  refine add_nonneg (u.hx _ _ _) ?_
  cases Log.recent u.request w (Log.pre w.val f) (f w) with
  | none => exact le_rfl
  | some x => exact u.edge_nn w x

def leg (t : ℕ) (w : Fin n) : Leg :=
  ⟨t,u.date w,((path k a).site t).val,((path k a).site (u.date w)).val⟩

theorem leg_price (t : ℕ) (w : Fin n) (h : (leg k u a t w).delta ≤ extra u f w) :
    (leg k u a t w).mass ≤ u.amount f w := by
  rw [amount_eq]
  exact (leg k u a t w).bound.trans (add_le_add (le_max_left _ _) h)

def order := (List.ofFn (id : Fin n → Fin n)).filter fun w => decide (i = f w)

def covered : List (Fin n) → Finset ℕ
  | [] => ∅
  | w :: ws => Ico (u.date w) (release w) ∪ covered ws

def chain : ℕ → List (Fin n) → Prop
  | _, [] => True
  | t, w :: ws =>
      Interval k W a tested (u.date w) (release w) ∧ t < u.date w ∧
        (leg k u a t w).delta ≤ extra u f w ∧ chain (release w) ws
end Visits

end Target.Owners

#print axioms Target.Owners.Visits.amount_eq
#print axioms Target.Owners.Visits.fresh
#print axioms Target.Owners.Visits.leg_price
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
