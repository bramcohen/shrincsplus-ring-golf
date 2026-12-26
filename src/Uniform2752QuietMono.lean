import Uniform2752QuietUnroll

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): seventh step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
floor and cap induction: the deficit solution is monotone in its start vector and its injections).
Statement first. `Dsol_mono`: if `Le D0 D0'` and `Le (I r) (I' r)` for every `r`, then `Le (Dsol bits I D0 n) (Dsol bits I' D0' n)`
for every `n`. The hypotheses are jointly satisfiable (take `I' = I`, `D0' = D0`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem Dsol_mono (bits : ℕ → ℕ) (I I' : ℕ → ℕ → ℕ) (D0 D0' : ℕ → ℕ)
    (h0 : Le D0 D0') (hI : ∀ r, Le (I r) (I' r)) :
    ∀ n : ℕ, Le (Dsol bits I D0 n) (Dsol bits I' D0' n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro r hr
    simp only [Dsol, vadd]
    exact Nat.add_le_add (U_le (bits n) ih r hr) (hI n r hr)

#print axioms Dsol_mono
end Short2755.Primary.RootGame.Alias29.Reentry
