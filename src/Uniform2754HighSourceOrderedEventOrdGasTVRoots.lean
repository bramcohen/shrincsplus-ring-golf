import Uniform2754HighSourceOrderedEventOrdGasTVBlock
/-!
A block holding both root kids (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`blk_Z3` : `Z 3 = 1 + 3 v + v^2 + 2 c st + c^2 st` (explicit).  `blk_roots_le` : if `Z 3 <= (1+v)^2 lam` (R3, the explicit inequality
`1 + 3 v + v^2 + 2 c st + c^2 st <= (1+v)^2 lam`, a numeric check per date), then for all `m`: `Z (m+3) <= (1+v)^2 lam^(m+1)`;
`blk_roots_le'` is the same with `n >= 3` and the exponent `n - 2`.  Together with `blk_z_le` (`Z n <= (1+v) lam^(n-1)`, one root kid at an end)
these are the two cases of Dan's root-kids lemma.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem blk_Z3 (v st c : ℚ) : blkZ v st c 3 = 1 + 3 * v + v ^ 2 + 2 * c * st + c ^ 2 * st := by
  have e0 : blkZ v st c 2 = blkZ v st c 1 + v * blkZ v st c 0 + c * blkW v st c 1 := blkZ_rec v st c 0
  have e1 : blkZ v st c 3 = blkZ v st c 2 + v * blkZ v st c 1 + c * blkW v st c 2 := blkZ_rec v st c 1
  have f : blkW v st c 2 = c * blkW v st c 1 + st * blkZ v st c 0 := blkW_rec v st c 0
  rw [e1, e0, f, blk_R2, blkW_one, blkZ_zero]
  ring

theorem blk_roots_le {v st c lam : ℚ} (hv : 0 ≤ v) (hst : 0 ≤ st) (hc : 0 ≤ c)
    (hD0 : 1 + v ≤ lam) (hE1 : 1 + c ≤ lam) (hD1 : 1 + 2 * v + c * st ≤ lam * (1 + v))
    (hR3 : 1 + 3 * v + v ^ 2 + 2 * c * st + c ^ 2 * st ≤ (1 + v) ^ 2 * lam) (m : ℕ) :
    blkZ v st c (m + 3) ≤ (1 + v) ^ 2 * lam ^ (m + 1) := by
  have hl : 0 ≤ lam := by linarith
  induction m with
  | zero =>
    have e : (1 + v) ^ 2 * lam ^ (0 + 1) = (1 + v) ^ 2 * lam := by ring
    rw [e]
    show blkZ v st c 3 ≤ (1 + v) ^ 2 * lam
    rw [blk_Z3]
    exact hR3
  | succ m ih =>
    calc blkZ v st c (m + 1 + 3) ≤ lam * blkZ v st c (m + 3) :=
          blk_R1' hv hst hc hD0 hE1 hD1 (m + 2)
      _ ≤ lam * ((1 + v) ^ 2 * lam ^ (m + 1)) := mul_le_mul_of_nonneg_left ih hl
      _ = (1 + v) ^ 2 * lam ^ (m + 1 + 1) := by ring

theorem blk_roots_le' {v st c lam : ℚ} (hv : 0 ≤ v) (hst : 0 ≤ st) (hc : 0 ≤ c)
    (hD0 : 1 + v ≤ lam) (hE1 : 1 + c ≤ lam) (hD1 : 1 + 2 * v + c * st ≤ lam * (1 + v))
    (hR3 : 1 + 3 * v + v ^ 2 + 2 * c * st + c ^ 2 * st ≤ (1 + v) ^ 2 * lam) (n : ℕ) (hn : 3 ≤ n) :
    blkZ v st c n ≤ (1 + v) ^ 2 * lam ^ (n - 2) := by
  have h := blk_roots_le hv hst hc hD0 hE1 hD1 hR3 (n - 3)
  have e : n - 3 + 3 = n := by omega
  have e2 : n - 3 + 1 = n - 2 := by omega
  rw [e, e2] at h
  exact h

#print axioms blk_Z3
#print axioms blk_roots_le
#print axioms blk_roots_le'
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
