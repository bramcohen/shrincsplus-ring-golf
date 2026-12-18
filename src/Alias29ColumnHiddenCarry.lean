import Alias29ColumnHiddenRate
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
variable {Msg D : Type} [DecidableEq Msg]
variable (g : Game D) (C : List D) (fee : Disc Msg D → ℕ → ℝ≥0∞)
def dueCount (j : ℕ) (t : St Salt Msg D × ℕ) :=
  if seenMain g.covered C t.1 then (1:ℝ≥0∞) else atCount fee t.1 (j+t.2)
variable (small : ∀ c n, fee c n ≤ 1)
variable (paid : ∀ c n, fee c n ≤ allowance (price g C) n)
include small in
theorem dueCount_le (j : ℕ) (t : St Salt Msg D × ℕ) : dueCount g C fee j t ≤ 1 := by
  unfold dueCount
  split
  · exact le_rfl
  · exact small _ _
include paid in
theorem clearCount (j q : ℕ) (s : St Salt Msg D) (ok : ¬seenMain g.covered C s) :
    dueCount g C fee j (s,0) ≤ allowance (price g C) (q+j) := by
  obtain ⟨lo,hi,_⟩ := rates g C
  rw [dueCount,if_neg ok,Nat.add_zero]
  refine (paid _ _).trans ?_
  induction q with
  | zero => rw [Nat.zero_add]
  | succ q ih =>
    rw [Nat.succ_add]
    exact ih.trans (le_self_add.trans (budget_next lo hi _))
theorem silent (o : g.oth = pure false) (s : St Salt Msg D) : otherStep (config g) s = pure s := by
  have h : (config g).oth = pure false := o
  rw [otherStep,h,pure_bind,Bool.or_false]
#print axioms clearCount
#print axioms silent
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
