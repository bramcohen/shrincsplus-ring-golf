import Uniform2752PhysSelect
import SignGiveUpCover2752

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (History)
open Phys (selectPhys jobPhys)
open ShrincsGolfCandidate.Match Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

variable {D : Finset Query} {Out : Type} {s : MachineState} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

theorem skip_bound (mark : Digest.Mark) (fs : History Digest.Place) (hj : fs.length < 26) :
    pr (fun a => selectPhys mark fs a = none) ≤ ((1 - 1/120000 : ℚ) : ℝ) := by
  have limit : (1/120000 : ℚ) ≤ Digest.floor fs.length :=
    Digest.floors.1.trans (Digest.floors.2.1.trans (Digest.floor_le hj))
  refine le_trans (pr_mono ?_) ((PhysSelect.skip_le mark fs).trans (Rat.cast_le.mpr ?_))
  · intro a fail
    unfold selectPhys at fail
    unfold PhysSelect.kind
    cases e : Digest.pick mark a with
    | none => rfl
    | some p =>
      by_cases blocked : PhysSelect.excluded fs p
      · simp [PhysSelect.kindOf,blocked]
      · simp [e,blocked,Option.filter] at fail
  · unfold Digest.floor at limit
    linarith

theorem skipped_frame {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256) :
    skipped (Refresh.frame (jobPhys mark visit) s n fs locked x (a,w)) =
      if selectPhys mark fs a = none then 1 else 0 := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, jobPhys]
  cases e : selectPhys mark fs a with
  | none => simp [skipped]
  | some p =>
    try simp only []
    split <;> simp [skipped]

theorem skip_mass (mark : Digest.Mark) (fs : History Digest.Place) (hj : fs.length < 26) :
    (𝔼 o : Refresh.Fresh D, ((if selectPhys mark fs o.1 = none then (1 : ℚ) else 0 : ℚ) : ℝ)) ≤
      ((1 - 1/120000 : ℚ) : ℝ) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  refine le_trans (le_of_eq ?_) (skip_bound mark fs hj)
  unfold pr
  refine Finset.expect_congr rfl fun a _ => ?_
  by_cases hp : selectPhys mark fs a = none <;> simp [hp]

end
end Uniform2752.GiveUp.LogRows
