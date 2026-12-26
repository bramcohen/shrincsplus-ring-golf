import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Uniform2752QuietNear
import Uniform2752QuietUnroll

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fourteenth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"expanding the recurrence, the two initial intervals and one injection per step give `lb` and `ub`").
Statement first. `Dsol_apply`: `Dsol bits I D0 n r = Ui (seg bits 0 n) D0 r + ∑ i ∈ range n, Ui (seg bits (i+1) (n-1-i)) (I i) r`.
`Dsol_between`: let every `bits i ≤ 1`; let `Le (vsmul k0 (cnt b0 L0)) D0 ≤ Le D0 (vsmul K0 (cnt b0 L0))` with `1 ≤ b0`; and for every `i`
let `Le (vsmul (fl i) (cnt (bb i) 3)) (I i)` and `Le (I i) (vsmul (cp i) (cnt (bb i) 3))` with `1 ≤ bb i`. Then for `r < 2049`:
`k0 * (2^n * L0 / 2049) + ∑ i ∈ range n, fl i * (2^(n-1-i) * 3 / 2049) ≤ Dsol bits I D0 n r` and
`Dsol bits I D0 n r ≤ K0 * ceiling (2^n * L0) + ∑ i ∈ range n, cp i * ceiling (2^(n-1-i) * 3)`.
The hypotheses are jointly satisfiable (`k0 = fl = 0`, `K0 = cp` large, vectors equal to a multiple of the band). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem Dsol_apply (bits : ℕ → ℕ) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) (n r : ℕ) :
    Dsol bits I D0 n r =
      Ui (seg bits 0 n) D0 r + ∑ i ∈ range n, Ui (seg bits (i + 1) (n - 1 - i)) (I i) r := by
  have h := congrFun (Dsol_unroll bits I D0 n) r
  exact h

theorem Dsol_between (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (k0 K0 b0 L0 : ℕ) (hb0 : 1 ≤ b0)
    (h0lo : Le (vsmul k0 (cnt b0 L0)) D0) (h0hi : Le D0 (vsmul K0 (cnt b0 L0)))
    (fl cp bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hlo : ∀ i, Le (vsmul (fl i) (cnt (bb i) 3)) (I i))
    (hhi : ∀ i, Le (I i) (vsmul (cp i) (cnt (bb i) 3))) (n r : ℕ) (hr : r < 2049) :
    k0 * (2 ^ n * L0 / 2049) + ∑ i ∈ range n, fl i * (2 ^ (n - 1 - i) * 3 / 2049) ≤
        Dsol bits I D0 n r ∧
      Dsol bits I D0 n r ≤
        K0 * ceiling (2 ^ n * L0) + ∑ i ∈ range n, cp i * ceiling (2 ^ (n - 1 - i) * 3) := by
  rw [Dsol_apply]
  have hseg0 := Ui_between (seg bits 0 n) (seg_le bits hbits 0 n) b0 L0 k0 K0 D0 h0lo h0hi hb0 r hr
  rw [seg_length] at hseg0
  have hterm : ∀ i : ℕ, i ∈ range n →
      fl i * (2 ^ (n - 1 - i) * 3 / 2049) ≤ Ui (seg bits (i + 1) (n - 1 - i)) (I i) r ∧
        Ui (seg bits (i + 1) (n - 1 - i)) (I i) r ≤ cp i * ceiling (2 ^ (n - 1 - i) * 3) := by
    intro i _
    have h := Ui_between (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
      (bb i) 3 (fl i) (cp i) (I i) (hlo i) (hhi i) (hbb i) r hr
    rw [seg_length] at h
    exact h
  constructor
  · exact Nat.add_le_add hseg0.1 (Finset.sum_le_sum (fun i hi => (hterm i hi).1))
  · exact Nat.add_le_add hseg0.2 (Finset.sum_le_sum (fun i hi => (hterm i hi).2))

#print axioms Dsol_apply
#print axioms Dsol_between
end Short2755.Primary.RootGame.Alias29.Reentry
