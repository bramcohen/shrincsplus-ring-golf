import Uniform2754ChainWarmProofTraceLight

/-! Statement and proofs; built by the lead before landing.

WalkGuard, inequality (1) of the note Uniform2754WorkerThreeWalkGuard §1: for every load `l ≤ 28`,
`16 ∑_{k=0}^l ∑_{F=0}^1 digit l k F ≤ 15 P` with `P = 2^500`, on the seed words `digits`.
`seedCheck` proves all 29 instances by `decide +kernel`. -/
namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536
set_option maxRecDepth 32000

/-- The seed mass at load `l`: both flag indices, all first coordinates `k ≤ l`. -/
def seedSum (l : Nat) : Nat := accumulate (fun k => accumulate (fun F => digit l k F) 2) (l+1)

/-- Inequality (1) at load `l`. -/
abbrev SeedAt (l : Nat) : Prop := 16 * seedSum l ≤ 15 * 2^500

theorem seedAll : (List.range 29).all (fun l => decide (SeedAt l)) = true := by
  decide +kernel

theorem seedCheck : ∀ l, l ≤ 28 → SeedAt l := by
  intro l hl
  have h := List.all_eq_true.mp seedAll l (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

#print axioms seedAll
#print axioms seedCheck
end WarmCore.Intake.Light
