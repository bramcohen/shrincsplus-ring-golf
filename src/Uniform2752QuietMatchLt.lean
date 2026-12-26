import Uniform2752QuietMatch

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): nineteenth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the floor and cap induction at step `n` only uses the injections of earlier steps `i < n`).
Statement first. `Dsol_two_lower_lt`, `Dsol_two_upper_lt`, `match_bounds_lt`: the statements of `Dsol_two_lower`,
`Dsol_two_upper` and `match_bounds` with every hypothesis on the injections (`1 ≤ bb i`, near, floor and cap sandwiches)
required only for `i < n`.
The hypotheses are jointly satisfiable (as for the originals; an unrestricted family satisfies the restricted hypotheses). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem Dsol_two_lower_lt (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (b0 L0 b1 L1 : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0lo : Le (vadd (cnt b0 L0) (cnt b1 L1)) D0)
    (n : ℕ) (fl bb : ℕ → ℕ) (hbb : ∀ i, i < n → 1 ≤ bb i)
    (hlo : ∀ i, i < n → Le (vsmul (fl i) (cnt (bb i) 3)) (I i)) (r : ℕ) (hr : r < 2049) :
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
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    have := Ui_ge_floor (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
      (bb i) 3 (fl i) (I i) (hlo i hi') (hbb i hi') r hr
    rw [seg_length] at this
    exact this
  have h' : Ui (seg bits 0 n) (cnt b0 L0) r + Ui (seg bits 0 n) (cnt b1 L1) r ≤
      Ui (seg bits 0 n) D0 r := h
  omega

theorem Dsol_two_upper_lt (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ)
    (b0 L0 b1 L1 k0 R0 : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0hi : Le D0 (vadd (cnt b0 L0) (cnt b1 L1)))
    (h01 : 2049 * k0 ≤ b0 + R0) (h02 : b0 + L0 ≤ 2049 * k0 + R0 + 1)
    (n : ℕ) (cp bb : ℕ → ℕ) (hbb : ∀ i, i < n → 1 ≤ bb i)
    (hnear : ∀ i, i < n → ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (hhi : ∀ i, i < n → Le (I i) (vsmul (cp i) (cnt (bb i) 3))) (r : ℕ) (hr : r = 1024 ∨ r = 1025) :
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
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    by_cases hh : 3 * 2 ^ (n - 1 - i) ≤ 1024
    · rw [if_pos hh]
      obtain ⟨k, hk1, hk2⟩ := hnear i hi'
      have := Ui_le_zero (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) k 2 (I i) (hhi i hi') (hbb i hi') hk1 (by omega)
        (by rw [seg_length]; exact hh) r hr
      omega
    · rw [if_neg hh]
      have := Ui_le_ceiling (seg bits (i + 1) (n - 1 - i)) (seg_le bits hbits (i + 1) (n - 1 - i))
        (bb i) 3 (cp i) (I i) (hhi i hi') (hbb i hi') r hr2
      rw [seg_length] at this
      exact this
  omega

#print axioms Dsol_two_lower_lt
#print axioms Dsol_two_upper_lt
end Short2755.Primary.RootGame.Alias29.Reentry

namespace Uniform2754.ChainDetailed.Product.DarkSurvival44
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem match_bounds_lt (k0 T n : ℕ) (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1)
    (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) (b0 b1 kk : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0lo : Le (vadd (cnt b0 (2 ^ k0)) (cnt b1 1)) D0)
    (h0hi : Le D0 (vadd (cnt b0 (2 ^ k0)) (cnt b1 1)))
    (h01 : 2049 * kk ≤ b0 + (2 ^ k0 - 1)) (h02 : b0 + 2 ^ k0 ≤ 2049 * kk + (2 ^ k0 - 1) + 1)
    (bb : ℕ → ℕ) (hbb : ∀ i, i < n → 1 ≤ bb i)
    (hnear : ∀ i, i < n → ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (hlo : ∀ i, i < n → Le (vsmul (loopFloor k0 T i) (cnt (bb i) 3)) (I i))
    (hhi : ∀ i, i < n → Le (I i) (vsmul (loopCap k0 T i) (cnt (bb i) 3)))
    (r : ℕ) (hr : r = 1024 ∨ r = 1025) (hD : Dsol bits I D0 n r ≤ 2 ^ n) :
    stepFloor k0 (k0 + n) (darkDeficitLoop k0 n k0 (T, [])) ≤ 2 ^ n - Dsol bits I D0 n r ∧
      2 ^ n - Dsol bits I D0 n r ≤ stepCap k0 (k0 + n) (darkDeficitLoop k0 n k0 (T, [])) := by
  have hr2 : r < 2049 := by omega
  have lower := Dsol_two_lower_lt bits hbits I D0 b0 (2 ^ k0) b1 1 hb0 hb1 h0lo
    n (loopFloor k0 T) bb hbb hlo r hr2
  have upper := Dsol_two_upper_lt bits hbits I D0 b0 (2 ^ k0) b1 1 kk (2 ^ k0 - 1) hb0 hb1 h0hi h01 h02
    n (loopCap k0 T) bb hbb hnear hhi r hr
  have e1 : ∀ m : ℕ, k0 + n - 1 - (k0 + m) = n - 1 - m := fun m => by omega
  have sF : sumInjFloor (k0 + n) (darkDeficitLoop k0 n k0 (T, [])).2 =
      ∑ i ∈ range n, loopFloor k0 T i * (2 ^ (n - 1 - i) * 3 / 2049) := by
    rw [sumInjFloor_loop]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [e1 m, Nat.mul_comm 3 (2 ^ (n - 1 - m))]
  have sC : sumInjCap1024 (k0 + n) (darkDeficitLoop k0 n k0 (T, [])).2 =
      ∑ i ∈ range n, (if 3 * 2 ^ (n - 1 - i) ≤ 1024 then 0
        else loopCap k0 T i * ceiling (2 ^ (n - 1 - i) * 3)) := by
    rw [sumInjCap1024_loop]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [e1 m, Nat.mul_comm 3 (2 ^ (n - 1 - m))]
  have hspan : k0 + n - k0 = n := by omega
  have hR : 2 ^ k0 - 1 + 1 = 2 ^ k0 := Nat.sub_add_cancel Nat.one_le_two_pow
  have hp : 2 ^ k0 * 2 ^ n = 2 ^ (k0 + n) := (pow_add 2 k0 n).symm
  have hq : 2 ^ n * 2 ^ k0 = 2 ^ (k0 + n) := by rw [Nat.mul_comm]; exact hp
  rw [hq, Nat.mul_one] at lower
  rw [Nat.mul_one] at upper
  simp only [stepFloor, stepCap, hspan, sF, sC]
  by_cases hh : k0 + n ≤ 10
  · have h1 : (2 ^ k0 - 1 + 1) * 2 ^ n ≤ 1024 := by
      rw [hR, hp]; exact (two_pow_le_iff _).mpr hh
    rw [if_pos h1] at upper
    simp only [if_pos hh]
    omega
  · have h1 : ¬ ((2 ^ k0 - 1 + 1) * 2 ^ n ≤ 1024) := by
      rw [hR, hp]; exact fun h => hh ((two_pow_le_iff _).mp h)
    rw [if_neg h1, hq] at upper
    simp only [if_neg hh]
    omega

#print axioms match_bounds_lt
end Uniform2754.ChainDetailed.Product.DarkSurvival44
