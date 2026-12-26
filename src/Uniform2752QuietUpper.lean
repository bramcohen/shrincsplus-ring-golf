import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Uniform2752QuietBounds

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): fifteenth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the upper bound `ub` with its two omissions, at the alternate parents `1024` and `1025`).
Statement first. `Ui_le_ceiling`: if `Le v (vsmul K (cnt b L))` and `1 ≤ b` then `Ui cs v r ≤ K * ceiling (2^cs.length * L)`
for bits `cs` (each `≤ 1`) and `r < 2049`. `Ui_le_zero`: if moreover the band is near `2049 * k` with radius `R + 1`
(`2049 * k ≤ b + R`, `b + L ≤ 2049 * k + R + 1`) and `(R + 1) * 2^cs.length ≤ 1024`, then `Ui cs v r = 0` for `r = 1024, 1025`.
`Dsol_upper_zero`: for bits `≤ 1`, `r = 1024 ∨ r = 1025`, a start vector `D0 ≤ K0 * cnt b0 L0` with the band near `2049 * k0`
with radius `R0 + 1`, and injections `I i ≤ cp i * cnt (bb i) 3` with every band `[bb i, bb i + 3)` near some `2049 * k`
(`2049 * k ≤ bb i + 2`, `bb i + 3 ≤ 2049 * k + 3`),
`Dsol bits I D0 n r ≤ (if (R0 + 1) * 2^n ≤ 1024 then 0 else K0 * ceiling (2^n * L0)) +
  ∑ i ∈ range n, (if 3 * 2^(n-1-i) ≤ 1024 then 0 else cp i * ceiling (2^(n-1-i) * 3))`.
The hypotheses are jointly satisfiable (`K0 = cp = 0` with zero vectors, any bands). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem Ui_le_ceiling (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L K : ℕ) (v : ℕ → ℕ)
    (hv : Le v (vsmul K (cnt b L))) (hb : 1 ≤ b) (r : ℕ) (hr : r < 2049) :
    Ui cs v r ≤ K * ceiling (2 ^ cs.length * L) := by
  have h1 := Ui_le cs hv r hr
  rw [Ui_smul] at h1
  have h2 := (Ui_cnt_bounds cs hcs b L r hb hr).2
  exact le_trans h1 (Nat.mul_le_mul_left K h2)

theorem Ui_le_zero (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L K k R : ℕ) (v : ℕ → ℕ)
    (hv : Le v (vsmul K (cnt b L))) (hb : 1 ≤ b) (h1 : 2049 * k ≤ b + R)
    (h2 : b + L ≤ 2049 * k + R + 1) (hbig : (R + 1) * 2 ^ cs.length ≤ 1024) (r : ℕ)
    (hr : r = 1024 ∨ r = 1025) : Ui cs v r = 0 := by
  have hr2 : r < 2049 := by omega
  have h3 := Ui_le cs hv r hr2
  rw [Ui_smul] at h3
  have h4 := Ui_cnt_zero_at cs hcs b L k R hb h1 h2 hbig r hr
  have h5 : vsmul K (Ui cs (cnt b L)) r = 0 := by
    unfold vsmul
    rw [h4, Nat.mul_zero]
  omega

theorem Dsol_upper_zero (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (K0 b0 L0 k0 R0 : ℕ) (hb0 : 1 ≤ b0) (h0hi : Le D0 (vsmul K0 (cnt b0 L0)))
    (h01 : 2049 * k0 ≤ b0 + R0) (h02 : b0 + L0 ≤ 2049 * k0 + R0 + 1)
    (cp bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hnear : ∀ i, ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (hhi : ∀ i, Le (I i) (vsmul (cp i) (cnt (bb i) 3))) (n r : ℕ) (hr : r = 1024 ∨ r = 1025) :
    Dsol bits I D0 n r ≤
      (if (R0 + 1) * 2 ^ n ≤ 1024 then 0 else K0 * ceiling (2 ^ n * L0)) +
        ∑ i ∈ range n, (if 3 * 2 ^ (n - 1 - i) ≤ 1024 then 0
          else cp i * ceiling (2 ^ (n - 1 - i) * 3)) := by
  have hr2 : r < 2049 := by omega
  rw [Dsol_apply]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum (fun i _ => ?_))
  · by_cases h : (R0 + 1) * 2 ^ n ≤ 1024
    · rw [if_pos h]
      have := Ui_le_zero (seg bits 0 n) (seg_le bits hbits 0 n) b0 L0 K0 k0 R0 D0 h0hi hb0 h01 h02
        (by rw [seg_length]; exact h) r hr
      omega
    · rw [if_neg h]
      have := Ui_le_ceiling (seg bits 0 n) (seg_le bits hbits 0 n) b0 L0 K0 D0 h0hi hb0 r hr2
      rw [seg_length] at this
      exact this
  · by_cases h : 3 * 2 ^ (n - 1 - i) ≤ 1024
    · rw [if_pos h]
      obtain ⟨k, hk1, hk2⟩ := hnear i
      have := Ui_le_zero (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) k 2 (I i) (hhi i) (hbb i) hk1 (by omega)
        (by rw [seg_length]; exact h) r hr
      omega
    · rw [if_neg h]
      have := Ui_le_ceiling (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) (I i) (hhi i) (hbb i) r hr2
      rw [seg_length] at this
      exact this

#print axioms Ui_le_ceiling
#print axioms Ui_le_zero
#print axioms Dsol_upper_zero
end Short2755.Primary.RootGame.Alias29.Reentry
