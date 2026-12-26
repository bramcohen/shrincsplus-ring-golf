import Uniform2752QuietAppend

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fifth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the recurrence `D_(t+1) = U_c D_t + I_t` with the target bit `c` of step `t`).
Statement first. `seg bits a n` is the list of bits `bits a, ..., bits (a+n-1)`. `seg_succ`: `seg bits a (n+1)` is
`seg bits a n` followed by `bits (a+n)`. `Ui_seg_succ`: `Ui (seg bits a (n+1)) p = U (bits (a+n)) (Ui (seg bits a n) p)`.
`seg_length`: the length is `n`. `seg_le`: if every `bits i ≤ 1` then every bit of `seg bits a n` is `≤ 1`.
`Dsol bits I D0 n` is the solution of the recurrence `D (n+1) = vadd (U (bits n) (D n)) (I n)` from `D 0 = D0`.
The hypotheses are jointly satisfiable (any bit stream, any injection family, any start vector). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- The bits `bits a, ..., bits (a + n - 1)`. -/
def seg (bits : ℕ → ℕ) (a n : ℕ) : List ℕ := (List.range n).map fun i => bits (a + i)

theorem seg_zero (bits : ℕ → ℕ) (a : ℕ) : seg bits a 0 = [] := by
  simp [seg]

theorem seg_succ (bits : ℕ → ℕ) (a n : ℕ) :
    seg bits a (n + 1) = seg bits a n ++ [bits (a + n)] := by
  simp [seg, List.range_succ]

theorem seg_length (bits : ℕ → ℕ) (a n : ℕ) : (seg bits a n).length = n := by
  simp [seg]

theorem seg_le (bits : ℕ → ℕ) (h : ∀ i, bits i ≤ 1) (a n : ℕ) : ∀ c ∈ seg bits a n, c ≤ 1 := by
  intro c hc
  simp only [seg, List.mem_map] at hc
  obtain ⟨i, _, rfl⟩ := hc
  exact h _

theorem Ui_seg_succ (bits : ℕ → ℕ) (a n : ℕ) (p : ℕ → ℕ) :
    Ui (seg bits a (n + 1)) p = U (bits (a + n)) (Ui (seg bits a n) p) := by
  rw [seg_succ, Ui_append]

/-- The solution of `D (n+1) = vadd (U (bits n) (D n)) (I n)` from `D 0 = D0`. -/
def Dsol (bits : ℕ → ℕ) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => D0
  | n + 1 => vadd (U (bits n) (Dsol bits I D0 n)) (I n)

#print axioms seg_succ
#print axioms seg_le
#print axioms Ui_seg_succ
end Short2755.Primary.RootGame.Alias29.Reentry
