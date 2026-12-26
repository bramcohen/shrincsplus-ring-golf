import Uniform2752QuietMatchLt

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twenty-first step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the floor and cap induction: "suppose `p_r` at `1024` and `1025` lies between `floor_r` and `cap_r` for `a ≤ r < t`").
Statement first. Abstract data: bits `bits n ≤ 1`; counts `N n r` (prefixes at residue `r` after `a + n` steps);
excluded mass `E n r`. Hypotheses: `hN : N n r ≤ 2^n` and `hrec : N (n+1) r + E n r = U (bits n) (N n) r` (`r < 2049`).
`Dsol_eq`: `Dsol bits E (fun r => 2^0 - N 0 r) n r = 2^n - N n r` for `r < 2049`.
`induct_bounds`: if moreover `2^0 - N 0 r = cnt b0 (2^k0) r + cnt b1 1 r` (`r < 2049`, band near `2049 * kk`, `1 ≤ b0`, `1 ≤ b1`),
`E i r = cnt (bb i) 3 r * N i (s i r)` with `s i r ∈ {1024, 1025}` and every `[bb i, bb i + 3)` near some `2049 * k`, then for all `n`
and `r ∈ {1024, 1025}`: `loopFloor k0 T n ≤ N n r ∧ N n r ≤ loopCap k0 T n`.
The hypotheses are jointly satisfiable in principle (they describe the silent-prefix counts of the note). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem Dsol_eq (bits : ℕ → ℕ) (E N : ℕ → ℕ → ℕ)
    (hN : ∀ n r, r < 2049 → N n r ≤ 2 ^ n)
    (hrec : ∀ n r, r < 2049 → N (n + 1) r + E n r = U (bits n) (N n) r) :
    ∀ n r, r < 2049 → Dsol bits E (fun r => 2 ^ 0 - N 0 r) n r = 2 ^ n - N n r := by
  intro n
  induction n with
  | zero => intro r _; rfl
  | succ n ih =>
    intro r hr
    have p1 : (1025 * (r + bits n)) % 2049 < 2049 := Nat.mod_lt _ (by decide)
    have p2 : (1025 * (r + bits n + 2048)) % 2049 < 2049 := Nat.mod_lt _ (by decide)
    have h1 := ih _ p1
    have h2 := ih _ p2
    have h3 := hrec n r hr
    have a1 := hN n _ p1
    have a2 := hN n _ p2
    have a3 := hN (n + 1) r hr
    have hsucc : Dsol bits E (fun r => 2 ^ 0 - N 0 r) (n + 1) r =
        Dsol bits E (fun r => 2 ^ 0 - N 0 r) n ((1025 * (r + bits n)) % 2049) +
          Dsol bits E (fun r => 2 ^ 0 - N 0 r) n ((1025 * (r + bits n + 2048)) % 2049) + E n r := rfl
    rw [hsucc, h1, h2]
    simp only [U] at h3
    have h4 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    omega

#print axioms Dsol_eq
end Short2755.Primary.RootGame.Alias29.Reentry

namespace Uniform2754.ChainDetailed.Product.DarkSurvival44
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem induct_bounds (k0 T : ℕ) (bits : ℕ → ℕ) (hbits : ∀ i, bits i ≤ 1)
    (E N : ℕ → ℕ → ℕ) (hN : ∀ n r, r < 2049 → N n r ≤ 2 ^ n)
    (hrec : ∀ n r, r < 2049 → N (n + 1) r + E n r = U (bits n) (N n) r)
    (b0 b1 kk : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
    (h0 : ∀ r, r < 2049 → 2 ^ 0 - N 0 r = cnt b0 (2 ^ k0) r + cnt b1 1 r)
    (h01 : 2049 * kk ≤ b0 + (2 ^ k0 - 1)) (h02 : b0 + 2 ^ k0 ≤ 2049 * kk + (2 ^ k0 - 1) + 1)
    (bb : ℕ → ℕ) (hbb : ∀ i, 1 ≤ bb i)
    (hnear : ∀ i, ∃ k, 2049 * k ≤ bb i + 2 ∧ bb i + 3 ≤ 2049 * k + 3)
    (s : ℕ → ℕ → ℕ) (hs : ∀ i r, r < 2049 → s i r = 1024 ∨ s i r = 1025)
    (hE : ∀ i r, r < 2049 → E i r = cnt (bb i) 3 r * N i (s i r)) :
    ∀ n r, (r = 1024 ∨ r = 1025) → loopFloor k0 T n ≤ N n r ∧ N n r ≤ loopCap k0 T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hr
    have hr2 : r < 2049 := by omega
    have h0lo : Le (vadd (cnt b0 (2 ^ k0)) (cnt b1 1)) (fun r => 2 ^ 0 - N 0 r) := by
      intro r' hr'
      have := h0 r' hr'
      show cnt b0 (2 ^ k0) r' + cnt b1 1 r' ≤ 2 ^ 0 - N 0 r'
      omega
    have h0hi : Le (fun r => 2 ^ 0 - N 0 r) (vadd (cnt b0 (2 ^ k0)) (cnt b1 1)) := by
      intro r' hr'
      have := h0 r' hr'
      show 2 ^ 0 - N 0 r' ≤ cnt b0 (2 ^ k0) r' + cnt b1 1 r'
      omega
    have hlo : ∀ i, i < n → Le (vsmul (loopFloor k0 T i) (cnt (bb i) 3)) (E i) := by
      intro i hi r' hr'
      have h := (ih i hi (s i r') (hs i r' hr')).1
      show loopFloor k0 T i * cnt (bb i) 3 r' ≤ E i r'
      rw [hE i r' hr', Nat.mul_comm]
      exact Nat.mul_le_mul_left _ h
    have hhi : ∀ i, i < n → Le (E i) (vsmul (loopCap k0 T i) (cnt (bb i) 3)) := by
      intro i hi r' hr'
      have h := (ih i hi (s i r') (hs i r' hr')).2
      show E i r' ≤ loopCap k0 T i * cnt (bb i) 3 r'
      rw [hE i r' hr', Nat.mul_comm (loopCap k0 T i)]
      exact Nat.mul_le_mul_left _ h
    have heq := Dsol_eq bits E N hN hrec n r hr2
    have hNle := hN n r hr2
    have hD : Dsol bits E (fun r => 2 ^ 0 - N 0 r) n r ≤ 2 ^ n := by
      rw [heq]; omega
    have hm := match_bounds_lt k0 T n bits hbits E (fun r => 2 ^ 0 - N 0 r) b0 b1 kk hb0 hb1 h0lo h0hi
      h01 h02 bb (fun i _ => hbb i) (fun i _ => hnear i) hlo hhi r hr hD
    rw [heq] at hm
    unfold loopFloor loopCap
    omega

#print axioms induct_bounds
end Uniform2754.ChainDetailed.Product.DarkSurvival44
