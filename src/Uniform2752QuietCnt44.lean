import Uniform2752QuietSilStart
import Uniform2752QuietDPFinal

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): thirty-sixth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"after the first `a` steps the counts follow the deficit recurrence, so the total at step `44` is bounded by the dark survivor maximum").
Statement first. `cntSil_ndp`: `cntSil z0 c u (a + m) r = Ndp (fun i => c (a + i)) (cntSil z0 c u a) m r`.
`sum_cntSil_le`: for `z0 < u`, `u * 2^a = 2048`:
`∑ r ∈ range 2049, cntSil z0 c u 44 r ≤ darkSurvivorsMax u a`
(start counts `cntSil_start`, `start_zero`, `start_le`, `start_cnt` with `b0 = 2049 - e`, `b1 = 2048 - (z0 * 2^a + e)`, `kk = 1`, then
`ndp_survivors_le_max`).
The hypotheses are jointly satisfiable (for example `u = 2048`, `a = 0`, `z0 = 0`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open Uniform2754.ChainDetailed.Product.DarkSurvival44
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem cntSil_ndp (z0 : ℕ) (c : ℕ → Bool) (u a : ℕ) :
    ∀ m r, cntSil z0 c u (a + m) r = Ndp (fun i => c (a + i)) (cntSil z0 c u a) m r := by
  intro m
  induction m with
  | zero => intro r; rfl
  | succ m ih =>
    intro r
    have hf : cntSil z0 c u (a + m) = Ndp (fun i => c (a + i)) (cntSil z0 c u a) m := funext ih
    show cntSil z0 c u (a + m + 1) r = dpStep (c (a + m)) (Ndp (fun i => c (a + i)) (cntSil z0 c u a) m) r
    rw [cntSil_succ, hf]

theorem sum_cntSil_le (z0 : ℕ) (c : ℕ → Bool) (u a : ℕ) (hz : z0 < u) (hu : u * 2 ^ a = 2048) :
    ∑ r ∈ range 2049, cntSil z0 c u 44 r ≤ darkSurvivorsMax u a := by
  have hu1 : 0 < u := by omega
  have hle : 2 ^ a ≤ u * 2 ^ a := by
    have := Nat.mul_le_mul_right (2 ^ a) hu1
    omega
  have hk : a ≤ 44 := by
    by_contra hcon
    have h12 : 2 ^ 12 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨e, he, hT⟩ := tl_split z0 c a
  have hP : (z0 + 1) * 2 ^ a ≤ 2048 := by
    rw [← hu]
    exact Nat.mul_le_mul_right _ hz
  have hP2 : (z0 + 1) * 2 ^ a = z0 * 2 ^ a + 2 ^ a := by rw [Nat.add_mul, Nat.one_mul]
  have hcw : tl z0 c a - z0 * 2 ^ a = e := by omega
  have hst : ∀ r, r < 2049 → cntSil z0 c u a r = startN0 (z0 * 2 ^ a) (2 ^ a) e r := by
    intro r hr
    have := cntSil_start z0 c u a r hz hu hr
    rwa [hcw] at this
  have hz0 : cntSil z0 c u a 0 = 0 := by
    rw [hst 0 (by norm_num)]
    exact start_zero _ _ _ he (by omega)
  have h1 : ∀ r, r < 2049 → cntSil z0 c u a r ≤ 1 := by
    intro r hr
    rw [hst r hr]
    exact start_le _ _ _ _
  have h0 : ∀ r, r < 2049 → 2 ^ 0 - cntSil z0 c u a r =
      cnt (2049 - e) (2 ^ a) r + cnt (2048 - (z0 * 2 ^ a + e)) 1 r := by
    intro r hr
    rw [Nat.pow_zero, hst r hr]
    exact start_cnt _ _ _ _ (by omega) he (by omega) hr
  have key := ndp_survivors_le_max u a hu hk (fun i => c (a + i)) (cntSil z0 c u a) hz0 h1
    (2049 - e) (2048 - (z0 * 2 ^ a + e)) 1 (by omega) (by omega) h0 (by omega) (by omega)
  have h44 : ∀ r, cntSil z0 c u 44 r = Ndp (fun i => c (a + i)) (cntSil z0 c u a) (44 - a) r := by
    intro r
    rw [← cntSil_ndp z0 c u a (44 - a) r, Nat.add_sub_of_le hk]
  rw [Finset.sum_congr rfl (fun r _ => h44 r)]
  exact key

#print axioms cntSil_ndp
#print axioms sum_cntSil_le
end Short2755.Primary.RootGame.Alias29.Reentry
