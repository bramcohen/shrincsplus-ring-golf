import Uniform2752QuietTotal

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): ninth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the total deficit lower bound `D_(t+1) ≥ 2 D_t + 3 floor_t`, the shape computed by `DarkSurvival44.darkDeficitStep`).
Statement first. `totalSeq T0 f n` is the recursion `T 0 = T0`, `T (n+1) = 2 * T n + f n`.
`Dsol_total_ge`: if every bit `bits m ≤ 1`, `T0 ≤ vtotal D0`, and `f m ≤ vtotal (I m)` for all `m`, then
`totalSeq T0 f n ≤ vtotal (Dsol bits I D0 n)` for every `n`. The hypotheses are jointly satisfiable
(`f m = 0`, `T0 = 0`, any vectors). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- `T 0 = T0`, `T (n + 1) = 2 * T n + f n`. -/
def totalSeq (T0 : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => T0
  | n + 1 => 2 * totalSeq T0 f n + f n

theorem Dsol_total_ge (bits : ℕ → ℕ) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) (T0 : ℕ) (f : ℕ → ℕ)
    (hb : ∀ m, bits m ≤ 1) (h0 : T0 ≤ vtotal D0) (hf : ∀ m, f m ≤ vtotal (I m)) :
    ∀ n : ℕ, totalSeq T0 f n ≤ vtotal (Dsol bits I D0 n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [vtotal_Dsol_succ bits I D0 n (hb n), totalSeq]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 ih) (hf n)

#print axioms Dsol_total_ge
end Short2755.Primary.RootGame.Alias29.Reentry
