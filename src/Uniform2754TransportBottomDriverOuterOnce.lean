import Uniform2754TransportBottomDriverOuterTrialMean
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

variable {f : Failures} (h : usable f) (t : Carry)
def failAt (r : Salt) (g : Salt → Answer) : ℚ :=
  1 - trial h t (fun i => g (r+i)) (2^26) (f.top,∅) 26
theorem inject (r : Salt) : ∀ i < 2^26, ∀ j < 2^26, r + (i : ℕ) = r + (j : ℕ) → i = j := by
  intro i hi j hj e
  have z := congrArg ZMod.val (add_left_cancel e)
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : i < 2^92),
    Nat.mod_eq_of_lt (by omega : j < 2^92)] at z
  exact z
theorem one_mean (r : Salt) :
    umean (Salt → Answer) (failAt h t r) = 1 - Wide.Scan2754.tries h t := by
  have e := trial_mean h t (fun i => r+i) (2^26) (f.top,∅) 26 (inject r)
  unfold failAt Wide.Scan2754.tries
  rw [← e]
  have sm (A : Type) [Fintype A] [Nonempty A] (p : A → ℚ) :
      (umean A fun a => 1 - p a) = 1 - umean A p := by
    have k := umean_add (fun a => 1 - p a) p
    simp only [sub_add_cancel,umean_const] at k
    exact eq_sub_of_add_eq k.symm
  exact sm _ _
theorem one_bound (r : Salt) :
    umean (Salt → Answer) (failAt h t r) ≤ 1/2^272 := by
  rw [one_mean]
  exact Wide.Scan2754.once _ _
#print axioms one_bound

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
