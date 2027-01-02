import Uniform2752QuietUnroll
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): eighth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the total deficit step `D_(t+1) = 2 D_t + (injected mass)` used by `DarkSurvival44.darkDeficitStep`).
Statement first. `vtotal p` is the sum of `p r` over the residues `r < 2049`.
`sum_perm`: for `e ≤ 4098`, `∑_(r<2049) p ((1025 * (r + e)) % 2049) = vtotal p` (a permutation of the residues).
`vtotal_U`: for `c ≤ 1`, `vtotal (U c p) = 2 * vtotal p`.
`vtotal_vadd`: `vtotal (vadd p q) = vtotal p + vtotal q`.
`vtotal_Dsol_succ`: `vtotal (Dsol bits I D0 (n+1)) = 2 * vtotal (Dsol bits I D0 n) + vtotal (I n)` when `bits n ≤ 1`.
The hypotheses are jointly satisfiable (any `p`, `c ≤ 1`, `e ≤ 4098`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Total over the residues `r < 2049`. -/
def vtotal (p : ℕ → ℕ) : ℕ := ∑ r ∈ range 2049, p r

theorem perm_left (e s : ℕ) (he : e ≤ 4098) (hs : s < 2049) :
    (1025 * ((2 * s + 4098 - e) % 2049 + e)) % 2049 = s := by
  omega

theorem perm_right (e r : ℕ) (he : e ≤ 4098) (hr : r < 2049) :
    (2 * ((1025 * (r + e)) % 2049) + 4098 - e) % 2049 = r := by
  omega

theorem sum_perm (e : ℕ) (he : e ≤ 4098) (p : ℕ → ℕ) :
    ∑ r ∈ range 2049, p ((1025 * (r + e)) % 2049) = vtotal p := by
  unfold vtotal
  refine Finset.sum_nbij' (fun r => (1025 * (r + e)) % 2049) (fun s => (2 * s + 4098 - e) % 2049)
    ?_ ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro s _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro r hr
    exact perm_right e r he (Finset.mem_range.mp hr)
  · intro s hs
    exact perm_left e s he (Finset.mem_range.mp hs)
  · intro r _
    rfl

theorem vtotal_vadd (p q : ℕ → ℕ) : vtotal (vadd p q) = vtotal p + vtotal q := by
  unfold vtotal vadd
  exact Finset.sum_add_distrib

theorem vtotal_U (c : ℕ) (hc : c ≤ 1) (p : ℕ → ℕ) : vtotal (U c p) = 2 * vtotal p := by
  have h1 := sum_perm c (by omega) p
  have h2 := sum_perm (c + 2048) (by omega) p
  simp only [← Nat.add_assoc] at h2
  unfold vtotal at h1 h2 ⊢
  unfold U
  rw [Finset.sum_add_distrib, h1, h2]
  omega

theorem vtotal_Dsol_succ (bits : ℕ → ℕ) (I : ℕ → ℕ → ℕ) (D0 : ℕ → ℕ) (n : ℕ) (hb : bits n ≤ 1) :
    vtotal (Dsol bits I D0 (n + 1)) = 2 * vtotal (Dsol bits I D0 n) + vtotal (I n) := by
  rw [Dsol, vtotal_vadd, vtotal_U _ hb]

#print axioms perm_left
#print axioms perm_right
#print axioms sum_perm
#print axioms vtotal_U
#print axioms vtotal_Dsol_succ
end Short2755.Primary.RootGame.Alias29.Reentry
