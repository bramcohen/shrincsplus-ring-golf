import Uniform2752QuietSeg

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): sixth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the expansion `D_n = U^n D_0 + ∑_(r<n) U^(n-1-r) I_r`).
Statement first. `Dsol_unroll`: for all `n`,
`Dsol bits I D0 n = vadd (Ui (seg bits 0 n) D0) (vsum (range n) (fun r => Ui (seg bits (r+1) (n-1-r)) (I r)))`.
The hypotheses are jointly satisfiable (any bit stream, injection family and start vector). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem Dsol_unroll (bits : ℕ → ℕ) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) : ∀ n : ℕ,
    Dsol bits I D0 n = vadd (Ui (seg bits 0 n) D0)
      (vsum (range n) (fun r => Ui (seg bits (r + 1) (n - 1 - r)) (I r))) := by
  intro n
  induction n with
  | zero =>
    funext r
    simp [Dsol, vadd, vsum, seg_zero, Ui]
  | succ n ih =>
    have key : ∀ r ∈ range n, U (bits n) (Ui (seg bits (r + 1) (n - 1 - r)) (I r)) =
        Ui (seg bits (r + 1) (n + 1 - 1 - r)) (I r) := by
      intro r hr
      have hr' : r < n := Finset.mem_range.mp hr
      have h1 : n + 1 - 1 - r = (n - 1 - r) + 1 := by omega
      have h2 : r + 1 + (n - 1 - r) = n := by omega
      rw [h1, Ui_seg_succ, h2]
    have e1 : U (bits n) (Ui (seg bits 0 n) D0) = Ui (seg bits 0 (n + 1)) D0 := by
      rw [Ui_seg_succ, Nat.zero_add]
    have h0 : n + 1 - 1 - n = 0 := by omega
    rw [Dsol, ih, U_add, U_vsum, e1]
    funext r
    simp only [vadd, vsum]
    have hs : ∑ i ∈ range n, U (bits n) (Ui (seg bits (i + 1) (n - 1 - i)) (I i)) r =
        ∑ i ∈ range n, Ui (seg bits (i + 1) (n + 1 - 1 - i)) (I i) r :=
      Finset.sum_congr rfl (fun i hi => congrFun (key i hi) r)
    have ht : Ui (seg bits (n + 1) (n + 1 - 1 - n)) (I n) r = I n r := by
      rw [h0, seg_zero]; rfl
    rw [Finset.sum_range_succ, hs, ht]
    omega

#print axioms Dsol_unroll
end Short2755.Primary.RootGame.Alias29.Reentry
