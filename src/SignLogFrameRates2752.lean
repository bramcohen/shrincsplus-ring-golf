import SignLogPrefix2752

/-! SignLogWeighted2752. Bound skips using the exact failure exclusions.
The locked cells of the comparison frame do not affect this test. -/
namespace Uniform2752.GiveUp.Phys.LogPrefix
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query}
  {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

private theorem skipped_frame {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256) :
    skipped (Refresh.frame (jobPhys mark visit) s n fs locked x (a, w)) =
      if selectPhys mark fs a = none then 1 else 0 := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, jobPhys]
  cases e : selectPhys mark fs a with
  | none => simp [skipped]
  | some p =>
    try simp only []
    split <;> simp [skipped]

theorem skip_frame {n : ℕ} (fs : History Digest.Place) (hj : fs.length < 26)
    (locked : Set D) (x : RetryPrefix.Env D (2^25)) :
    (𝔼 o : Refresh.Fresh D, (skipped (Refresh.frame (jobPhys mark visit) s n fs locked x o) : ℝ))
      ≤ ((1 - 1/120000 : ℚ) : ℝ) := by
  have hs : pr (fun a => selectPhys mark fs a = none) ≤
      ((1 - Digest.acceptance + fs.length * Digest.lastMax : ℚ) : ℝ) := by
    refine le_trans ?_ (PhysSelect.skip_le mark fs)
    apply pr_mono
    intro a h
    unfold selectPhys at h
    unfold PhysSelect.kind
    cases ha : Digest.pick mark a with
    | none => rfl
    | some p =>
      by_cases ex : PhysSelect.excluded fs p
      · simp [PhysSelect.kindOf, ex]
      · simp [ha, Option.filter, ex] at h
  have hlo := Digest.floors.1.trans (Digest.floors.2.1.trans (Digest.floor_le hj))
  have hcap : 1 - Digest.acceptance + fs.length * Digest.lastMax ≤ 1 - 1/120000 := by
    refine le_trans (le_of_eq ?_) (sub_le_sub_left hlo 1)
    unfold Digest.floor
    ring
  refine le_trans (le_of_eq ?_) (hs.trans (Rat.cast_le.mpr hcap))
  rw [← Finset.univ_product_univ, Finset.expect_product]
  unfold pr
  refine Finset.expect_congr rfl fun a _ => ?_
  simp only [skipped_frame, Fintype.expect_const]
  by_cases ha : selectPhys mark fs a = none <;> simp [ha]

#print axioms skip_frame
end
end Uniform2752.GiveUp.Phys.LogPrefix
