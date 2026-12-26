import Uniform2752QuietTwoBand
import Uniform2752QuietLoopList

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): eighteenth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"subtracting the bounds from `b_t` gives exactly the next floor and cap of `darkDeficitStep`").
Statement first. `match_bounds`: let `loop = darkDeficitLoop k0 n k0 (T, [])`. Take bits `≤ 1`, a start vector `D0` equal (as a
two-sided `Le`) to `cnt b0 (2^k0) + cnt b1 1` with the band `[b0, b0 + 2^k0)` near `2049 * kk` with radius `2^k0`,
injections `I i` between `loopFloor k0 T i` and `loopCap k0 T i` times a length-3 band at `bb i` (near some `2049 * k`),
`r = 1024 ∨ r = 1025`, and `Dsol bits I D0 n r ≤ 2^n`. Then
`stepFloor k0 (k0 + n) loop ≤ 2^n - Dsol bits I D0 n r` and `2^n - Dsol bits I D0 n r ≤ stepCap k0 (k0 + n) loop`.
The hypotheses are jointly satisfiable (`D0` the sum of the two band vectors, injections the zero vector with zero floors). -/

namespace Uniform2754.ChainDetailed.Product.DarkSurvival44
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem two_pow_le_iff (t : ℕ) : 2 ^ t ≤ 1024 ↔ t ≤ 10 := by
  have h : (1024 : ℕ) = 2 ^ 10 := by norm_num
  rw [h]
  exact Nat.pow_le_pow_iff_right (by decide)

theorem match_bounds (k0 T n : ℕ) (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1)
    (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) (b0 b1 kk : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0lo : Le (vadd (cnt b0 (2 ^ k0)) (cnt b1 1)) D0)
    (h0hi : Le D0 (vadd (cnt b0 (2 ^ k0)) (cnt b1 1)))
    (h01 : 2049 * kk ≤ b0 + (2 ^ k0 - 1)) (h02 : b0 + 2 ^ k0 ≤ 2049 * kk + (2 ^ k0 - 1) + 1)
    (bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hnear : ∀ i, ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (hlo : ∀ i, Le (vsmul (loopFloor k0 T i) (cnt (bb i) 3)) (I i))
    (hhi : ∀ i, Le (I i) (vsmul (loopCap k0 T i) (cnt (bb i) 3)))
    (r : ℕ) (hr : r = 1024 ∨ r = 1025) (hD : Dsol bits I D0 n r ≤ 2 ^ n) :
    stepFloor k0 (k0 + n) (darkDeficitLoop k0 n k0 (T, [])) ≤ 2 ^ n - Dsol bits I D0 n r ∧
      2 ^ n - Dsol bits I D0 n r ≤ stepCap k0 (k0 + n) (darkDeficitLoop k0 n k0 (T, [])) := by
  have hr2 : r < 2049 := by omega
  have lower := Dsol_two_lower bits hbits I D0 b0 (2 ^ k0) b1 1 hb0 hb1 h0lo
    (loopFloor k0 T) bb hbb hlo n r hr2
  have upper := Dsol_two_upper bits hbits I D0 b0 (2 ^ k0) b1 1 kk (2 ^ k0 - 1) hb0 hb1 h0hi h01 h02
    (loopCap k0 T) bb hbb hnear hhi n r hr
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

#print axioms match_bounds
end Uniform2754.ChainDetailed.Product.DarkSurvival44
