import Uniform2752QuietInduct
import Uniform2752QuietSumCnt
import Uniform2752QuietLoopList

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twenty-second step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the total deficit after `n` steps is at least the recursion computed by `DarkSurvival44.darkDeficitLoop`, hence the survivors
are at most `darkSurvivorsMax`).
Statement first. Abstract data as in `induct_bounds`: bits `bits n ≤ 1`, counts `N n r ≤ 2^n`, excluded mass `E n r`,
`N (n+1) r + E n r = U (bits n) (N n) r`, start deficit `2^0 - N 0 r = cnt b0 (2^k0) r + cnt b1 1 r`, injections
`E i r = cnt (bb i) 3 r * N i (s i r)` with `s i r ∈ {1024, 1025}` and the length-3 bands near multiples of `2049`.
`total_ge`: `(darkDeficitLoop k0 n k0 (2^k0 + 1, [])).1 ≤ ∑ r ∈ range 2049, (2^n - N n r)`.
`survivors_le_max`: if `u * 2^k0 = 2048` and `k0 ≤ 44`, then `∑ r ∈ range 2049, N (44 - k0) r ≤ darkSurvivorsMax u k0`.
The hypotheses are jointly satisfiable in principle (they describe the silent-prefix counts of the note). -/

namespace Uniform2754.ChainDetailed.Product.DarkSurvival44
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem total_ge (k0 : ℕ) (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1)
    (E N : ℕ → ℕ → ℕ) (hN : ∀ n r, r < 2049 → N n r ≤ 2 ^ n)
    (hrec : ∀ n r, r < 2049 → N (n + 1) r + E n r = U (bits n) (N n) r)
    (b0 b1 kk : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0 : ∀ r, r < 2049 → 2 ^ 0 - N 0 r = cnt b0 (2 ^ k0) r + cnt b1 1 r)
    (h01 : 2049 * kk ≤ b0 + (2 ^ k0 - 1)) (h02 : b0 + 2 ^ k0 ≤ 2049 * kk + (2 ^ k0 - 1) + 1)
    (bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hnear : ∀ i, ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (s : ℕ → ℕ → ℕ) (hs : ∀ i r, r < 2049 → s i r = 1024 ∨ s i r = 1025)
    (hE : ∀ i r, r < 2049 → E i r = cnt (bb i) 3 r * N i (s i r)) (n : ℕ) :
    (darkDeficitLoop k0 n k0 (2 ^ k0 + 1, [])).1 ≤ ∑ r ∈ range 2049, (2 ^ n - N n r) := by
  have hib := induct_bounds k0 (2 ^ k0 + 1) bits hbits E N hN hrec b0 b1 kk hb0 hb1 h0 h01 h02
    bb hbb hnear s hs hE
  have hD0 : vtotal (fun r => 2 ^ 0 - N 0 r) = 2 ^ k0 + 1 := by
    have e : vtotal (fun r => 2 ^ 0 - N 0 r) = vtotal (vadd (cnt b0 (2 ^ k0)) (cnt b1 1)) := by
      unfold vtotal
      refine Finset.sum_congr rfl (fun r hr => ?_)
      exact h0 r (Finset.mem_range.mp hr)
    rw [e, vtotal_two_bands]
  have hf : ∀ m, 3 * loopFloor k0 (2 ^ k0 + 1) m ≤ vtotal (E m) := by
    intro m
    have h1 : vtotal (vsmul (loopFloor k0 (2 ^ k0 + 1) m) (cnt (bb m) 3)) ≤ vtotal (E m) := by
      unfold vtotal
      refine Finset.sum_le_sum (fun r hr => ?_)
      have hr2 := Finset.mem_range.mp hr
      have hl := (hib m (s m r) (hs m r hr2)).1
      show loopFloor k0 (2 ^ k0 + 1) m * cnt (bb m) 3 r ≤ E m r
      rw [hE m r hr2, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hl
    rw [vtotal_vsmul, vtotal_cnt] at h1
    omega
  have key := Dsol_total_ge bits E (fun r => 2 ^ 0 - N 0 r) (2 ^ k0 + 1)
    (fun m => 3 * loopFloor k0 (2 ^ k0 + 1) m) hbits hD0.ge hf n
  have heq : vtotal (Dsol bits E (fun r => 2 ^ 0 - N 0 r) n) = ∑ r ∈ range 2049, (2 ^ n - N n r) := by
    unfold vtotal
    exact Finset.sum_congr rfl (fun r hr => Dsol_eq bits E N hN hrec n r (Finset.mem_range.mp hr))
  rw [darkDeficitLoop_fst, ← heq]
  exact key

theorem survivors_le_max (u k0 : ℕ) (hu : u * 2 ^ k0 = 2048) (hk : k0 ≤ 44)
    (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1)
    (E N : ℕ → ℕ → ℕ) (hN : ∀ n r, r < 2049 → N n r ≤ 2 ^ n)
    (hrec : ∀ n r, r < 2049 → N (n + 1) r + E n r = U (bits n) (N n) r)
    (b0 b1 kk : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0 : ∀ r, r < 2049 → 2 ^ 0 - N 0 r = cnt b0 (2 ^ k0) r + cnt b1 1 r)
    (h01 : 2049 * kk ≤ b0 + (2 ^ k0 - 1)) (h02 : b0 + 2 ^ k0 ≤ 2049 * kk + (2 ^ k0 - 1) + 1)
    (bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hnear : ∀ i, ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (s : ℕ → ℕ → ℕ) (hs : ∀ i r, r < 2049 → s i r = 1024 ∨ s i r = 1025)
    (hE : ∀ i r, r < 2049 → E i r = cnt (bb i) 3 r * N i (s i r)) :
    ∑ r ∈ range 2049, N (44 - k0) r ≤ darkSurvivorsMax u k0 := by
  have hM : darkDeficitMin k0 ≤ ∑ r ∈ range 2049, (2 ^ (44 - k0) - N (44 - k0) r) :=
    total_ge k0 bits hbits E N hN hrec b0 b1 kk hb0 hb1 h0 h01 h02 bb hbb hnear s hs hE (44 - k0)
  have hsplit : (∑ r ∈ range 2049, (2 ^ (44 - k0) - N (44 - k0) r)) + ∑ r ∈ range 2049, N (44 - k0) r
      = 2049 * 2 ^ (44 - k0) := by
    have hc : ∀ r ∈ range 2049,
        (2 ^ (44 - k0) - N (44 - k0) r + N (44 - k0) r) = 2 ^ (44 - k0) := fun r hr =>
      Nat.sub_add_cancel (hN (44 - k0) r (Finset.mem_range.mp hr))
    rw [← Finset.sum_add_distrib, Finset.sum_const_nat hc, Finset.card_range]
  have h44 : 2 ^ 44 = 2 ^ k0 * 2 ^ (44 - k0) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := by
    cases u with
    | zero => simp at hu
    | succ u' => exact ⟨u', rfl⟩
  have h1 : u' * 2 ^ k0 + 2 ^ k0 = 2048 := by
    have := Nat.add_mul u' 1 (2 ^ k0)
    rw [Nat.one_mul] at this
    omega
  have e : u' * (2 ^ k0 * 2 ^ (44 - k0)) + (2 ^ k0 + 1) * 2 ^ (44 - k0) = 2049 * 2 ^ (44 - k0) := by
    have h2 : u' * 2 ^ k0 + (2 ^ k0 + 1) = 2049 := by omega
    rw [← Nat.mul_assoc, ← Nat.add_mul, h2]
  unfold darkSurvivorsMax
  rw [Nat.add_sub_cancel, h44]
  omega

#print axioms total_ge
#print axioms survivors_le_max
end Uniform2754.ChainDetailed.Product.DarkSurvival44
