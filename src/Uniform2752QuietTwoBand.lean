import Uniform2752QuietUpper

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): seventeenth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"the two initial intervals have lengths `2^t` and `b_t`": the start vector `D_a` is a band of length `2^a` plus one site).
Statement first. `Ui_ge_floor`: if `Le (vsmul k (cnt b L)) v` and `1 ≤ b` then `k * (2^cs.length * L / 2049) ≤ Ui cs v r`.
`Dsol_two_lower`: with every `bits i ≤ 1`, `Le (vadd (cnt b0 L0) (cnt b1 L1)) D0`, `1 ≤ b0`, `1 ≤ b1`, and each
injection `Le (vsmul (fl i) (cnt (bb i) 3)) (I i)` with `1 ≤ bb i`, for `r < 2049`:
`2^n * L0 / 2049 + 2^n * L1 / 2049 + ∑ i ∈ range n, fl i * (2^(n-1-i) * 3 / 2049) ≤ Dsol bits I D0 n r`.
`Dsol_two_upper`: with `Le D0 (vadd (cnt b0 L0) (cnt b1 L1))`, band `0` near `2049 * k0` with radius `R0 + 1`,
injections `Le (I i) (vsmul (cp i) (cnt (bb i) 3))` whose bands `[bb i, bb i + 3)` are near some `2049 * k`, and `r = 1024 ∨ r = 1025`:
`Dsol bits I D0 n r ≤ (if (R0 + 1) * 2^n ≤ 1024 then 0 else ceiling (2^n * L0)) + ceiling (2^n * L1) +
  ∑ i ∈ range n, (if 3 * 2^(n-1-i) ≤ 1024 then 0 else cp i * ceiling (2^(n-1-i) * 3))`.
The hypotheses are jointly satisfiable (`D0` the sum of the two band vectors, `fl = 0`, `cp` large). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem Ui_ge_floor (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L k : ℕ) (v : ℕ → ℕ)
    (hv : Le (vsmul k (cnt b L)) v) (hb : 1 ≤ b) (r : ℕ) (hr : r < 2049) :
    k * (2 ^ cs.length * L / 2049) ≤ Ui cs v r := by
  have h1 := Ui_le cs hv r hr
  rw [Ui_smul] at h1
  have h2 := (Ui_cnt_bounds cs hcs b L r hb hr).1
  exact le_trans (Nat.mul_le_mul_left k h2) h1

theorem Dsol_two_lower (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (b0 L0 b1 L1 : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0lo : Le (vadd (cnt b0 L0) (cnt b1 L1)) D0)
    (fl bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hlo : ∀ i, Le (vsmul (fl i) (cnt (bb i) 3)) (I i)) (n r : ℕ) (hr : r < 2049) :
    2 ^ n * L0 / 2049 + 2 ^ n * L1 / 2049 + ∑ i ∈ range n, fl i * (2 ^ (n - 1 - i) * 3 / 2049) ≤
      Dsol bits I D0 n r := by
  rw [Dsol_apply]
  have hcs := seg_le bits hbits 0 n
  have h := Ui_le (seg bits 0 n) h0lo r hr
  rw [Ui_add] at h
  have e0 := (Ui_cnt_bounds (seg bits 0 n) hcs b0 L0 r hb0 hr).1
  have e1 := (Ui_cnt_bounds (seg bits 0 n) hcs b1 L1 r hb1 hr).1
  rw [seg_length] at e0 e1
  have hsum : ∑ i ∈ range n, fl i * (2 ^ (n - 1 - i) * 3 / 2049) ≤
      ∑ i ∈ range n, Ui (seg bits (i + 1) (n - 1 - i)) (I i) r := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := Ui_ge_floor (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
      (bb i) 3 (fl i) (I i) (hlo i) (hbb i) r hr
    rw [seg_length] at this
    exact this
  have h' : Ui (seg bits 0 n) (cnt b0 L0) r + Ui (seg bits 0 n) (cnt b1 L1) r ≤
      Ui (seg bits 0 n) D0 r := h
  omega

theorem Dsol_two_upper (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (b0 L0 b1 L1 k0 R0 : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0hi : Le D0 (vadd (cnt b0 L0) (cnt b1 L1)))
    (h01 : 2049 * k0 ≤ b0 + R0) (h02 : b0 + L0 ≤ 2049 * k0 + R0 + 1)
    (cp bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hnear : ∀ i, ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (hhi : ∀ i, Le (I i) (vsmul (cp i) (cnt (bb i) 3))) (n r : ℕ) (hr : r = 1024 ∨ r = 1025) :
    Dsol bits I D0 n r ≤
      (if (R0 + 1) * 2 ^ n ≤ 1024 then 0 else ceiling (2 ^ n * L0)) + ceiling (2 ^ n * L1) +
        ∑ i ∈ range n, (if 3 * 2 ^ (n - 1 - i) ≤ 1024 then 0
          else cp i * ceiling (2 ^ (n - 1 - i) * 3)) := by
  have hr2 : r < 2049 := by omega
  rw [Dsol_apply]
  have hcs := seg_le bits hbits 0 n
  have h := Ui_le (seg bits 0 n) h0hi r hr2
  rw [Ui_add] at h
  have h' : Ui (seg bits 0 n) D0 r ≤
      Ui (seg bits 0 n) (cnt b0 L0) r + Ui (seg bits 0 n) (cnt b1 L1) r := h
  have e1 := (Ui_cnt_bounds (seg bits 0 n) hcs b1 L1 r hb1 hr2).2
  rw [seg_length] at e1
  have e0 : Ui (seg bits 0 n) (cnt b0 L0) r ≤
      (if (R0 + 1) * 2 ^ n ≤ 1024 then 0 else ceiling (2 ^ n * L0)) := by
    by_cases hh : (R0 + 1) * 2 ^ n ≤ 1024
    · rw [if_pos hh]
      have := Ui_cnt_zero_at (seg bits 0 n) hcs b0 L0 k0 R0 hb0 h01 h02
        (by rw [seg_length]; exact hh) r hr
      omega
    · rw [if_neg hh]
      have := (Ui_cnt_bounds (seg bits 0 n) hcs b0 L0 r hb0 hr2).2
      rw [seg_length] at this
      exact this
  have hsum : ∑ i ∈ range n, Ui (seg bits (i + 1) (n - 1 - i)) (I i) r ≤
      ∑ i ∈ range n, (if 3 * 2 ^ (n - 1 - i) ≤ 1024 then 0
        else cp i * ceiling (2 ^ (n - 1 - i) * 3)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases hh : 3 * 2 ^ (n - 1 - i) ≤ 1024
    · rw [if_pos hh]
      obtain ⟨k, hk1, hk2⟩ := hnear i
      have := Ui_le_zero (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) k 2 (I i) (hhi i) (hbb i) hk1 (by omega)
        (by rw [seg_length]; exact hh) r hr
      omega
    · rw [if_neg hh]
      have := Ui_le_ceiling (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) (I i) (hhi i) (hbb i) r hr2
      rw [seg_length] at this
      exact this
  omega

#print axioms Ui_ge_floor
#print axioms Dsol_two_lower
#print axioms Dsol_two_upper
end Short2755.Primary.RootGame.Alias29.Reentry
