import Uniform2752WalkGuardBridge

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: the nested sum over the steps
`(n,t,h)` of one row (`n ≤ L`, `t ≤ n`, `h ≤ min t 1`, as in `dot` and `entries`) is the sum over
the finite set `stepsAt q` cut at `n ≤ L` (`bridge_steps`). -/
namespace WarmCore.Intake.Light
open Finset

theorem bridge_steps (q L : Nat) (hL : L ≤ q) (f : Nat × Nat × Nat → Nat) :
    ∑ n ∈ range (L + 1), ∑ t ∈ range (n + 1), ∑ h ∈ range (min t 1 + 1), f (n, t, h) =
      ∑ s ∈ (stepsAt q).filter (fun s => s.1 ≤ L), f s := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => (x.1, x.2.1, x.2.2))
    (fun y => ⟨y.1, y.2.1, y.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, t, h⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, stepsAt, Finset.mem_filter,
      Finset.mem_product] at hx ⊢
    omega
  · rintro ⟨n, t, h⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, stepsAt, Finset.mem_filter,
      Finset.mem_product] at hx ⊢
    omega
  · intro x _
    rfl
  · intro y _
    rfl
  · intro x _
    rfl

#print axioms bridge_steps
end WarmCore.Intake.Light
