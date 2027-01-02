import SignLogCapMomentSharedSheet2752
import SignLogCapMomentStages2752

/-! Shared observation fibers and stage coefficients. See SharedReplayStageLaw2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark Place pick)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Digest (width)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false

private theorem shared_width_of_pick {mk : Mark} {fs : History Place} {a : BitVec 256}
    {s : ℕ} {w : Width} (sh : Uniform2752.PhysSelect.kind mk fs a = .shared s w) :
    (pick mk a).map width = some w := by
  unfold Uniform2752.PhysSelect.kind at sh
  cases hp : pick mk a with
  | none => rw [hp] at sh; cases sh
  | some p =>
    rw [hp] at sh
    unfold Uniform2752.PhysSelect.kindOf at sh
    by_cases excluded : Uniform2752.PhysSelect.excluded fs p
    · rw [if_pos excluded] at sh
      cases sh
    · rw [if_neg excluded] at sh
      split at sh <;> cases sh <;> rfl

/-- Within the shared event, the stage context already fixes the width. -/
theorem shared_width_of_ctx {D : Finset Query} {α : Type}
    (sk : SecretKey) (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark) (r0 : (D → BitVec 256) → Prop)
    {g g' : D → BitVec 256} (ctx : ctxOf sk top m i r0 g = ctxOf sk top m i r0 g') :
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    kindAt sub sk tree mark i (m, g) = .shared →
    kindAt sub sk tree mark i (m, g') = .shared →
    widthAt sub sk tree mark i (m, g) = widthAt sub sk tree mark i (m, g') := by
  intro tree mark shared shared'
  have hm : mark (m, g) = mark (m, g') := congrArg (fun c => mark0 m c.1) ctx
  have ha : scanReply sub sk i (m, g) = scanReply sub sk i (m, g') := congrArg (fun c => c.2.2.1) ctx
  obtain ⟨w, hw⟩ := shared_kind_at sk tree mark sub shared
  obtain ⟨w', hw'⟩ := shared_kind_at sk tree mark sub shared'
  unfold widthAt
  rw [hw, hw']
  have p := shared_width_of_pick hw
  have p' := shared_width_of_pick hw'
  change (pick (mark (m, g)) (scanReply sub sk i (m, g))).map width = some w at p
  change (pick (mark (m, g')) (scanReply sub sk i (m, g'))).map width = some w' at p'
  rw [hm, ha] at p
  exact Option.some.inj (p.symm.trans p')

/-- Extract the pass and fail price inequalities from the same conditional bounds. -/
theorem shared_stage_pass_fail {X : Type} [Fintype X] (E pass Good : X → Prop)
    (cost : X → ℕ) (ord hard bad fail : ℝ) (hn : 0 ≤ hard)
    (hord : (𝔼 x : X, if E x ∧ pass x ∧ Good x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      ord * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hcap : ∀ x, E x → blockRate BUDGET_SIGN ^ cost x ≤ hard)
    (hbad : (𝔼 x : X, if E x ∧ pass x ∧ ¬ Good x then (1 : ℝ) else 0) ≤
      bad * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (hfail : (𝔼 x : X, if E x ∧ ¬ pass x then (1 : ℝ) else 0) ≤
      fail * (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    ((𝔼 x : X, if E x ∧ pass x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
        (ord + hard * bad) * (𝔼 x : X, if E x then (1 : ℝ) else 0)) ∧
    ((𝔼 x : X, if E x ∧ ¬ pass x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
        hard * fail * (𝔼 x : X, if E x then (1 : ℝ) else 0)) := by
  constructor
  · have split := stage_succ_fail_split E pass Good cost 1 0 ord hard bad fail
      zero_le_one le_rfl hn hord hcap hbad hfail
    have eq :
        (𝔼 x : X, if E x ∧ pass x then blockRate BUDGET_SIGN ^ cost x else 0) =
        (𝔼 x : X, if E x then blockRate BUDGET_SIGN ^ cost x * (if pass x then 1 else 0) else 0) :=
      expect_congr rfl fun x _ => by by_cases e : E x <;> by_cases p : pass x <;> simp [e, p]
    rw [eq]
    simpa only [mul_one, mul_zero, add_zero] using split
  · have split := stage_succ_fail_split E pass Good cost 0 1 ord hard bad fail
      le_rfl zero_le_one hn hord hcap hbad hfail
    have eq :
        (𝔼 x : X, if E x ∧ ¬ pass x then blockRate BUDGET_SIGN ^ cost x else 0) =
        (𝔼 x : X, if E x then blockRate BUDGET_SIGN ^ cost x * (if pass x then 0 else 1) else 0) :=
      expect_congr rfl fun x _ => by by_cases e : E x <;> by_cases p : pass x <;> simp [e, p]
    rw [eq]
    simpa only [mul_zero, mul_one, zero_add] using split

#print axioms shared_width_of_ctx
#print axioms shared_stage_pass_fail

end
end Alias29.U2752.LogCap.Price
