import Uniform2752WalkGuardReindex

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.2 of the note Uniform2754WorkerThreeWalkGuard: the nested `accumulate` over the rows
`(l,i,g,F,G)` (ranges `l ≤ q`, `i ≤ q-l`, `g ≤ q-l-i`, `F ≤ min i 1`, `G ≤ min g 1`, as in `guards`
and `gross`) is the sum over the finite set `rowsAt q` (`bridge_rows`). -/
namespace WarmCore.Intake.Light
open Finset Token

theorem bridge_rows (q : Nat) (f : Nat × Nat × Nat × Nat × Nat → Nat) :
    accumulate (fun l => accumulate (fun i => accumulate (fun g => accumulate (fun F =>
      accumulate (fun G => f (l, i, g, F, G)) (min g 1 + 1)) (min i 1 + 1))
        (q - l - i + 1)) (q - l + 1)) (q + 1) = ∑ x ∈ rowsAt q, f x := by
  simp only [acc_eq, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
    (fun y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, i, g, F, G⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, rowsAt, Finset.mem_filter,
      Finset.mem_product] at hx ⊢
    omega
  · rintro ⟨l, i, g, F, G⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, rowsAt, Finset.mem_filter,
      Finset.mem_product] at hx ⊢
    omega
  · intro x _
    rfl
  · intro y _
    rfl
  · intro x _
    rfl

#print axioms bridge_rows
end WarmCore.Intake.Light
