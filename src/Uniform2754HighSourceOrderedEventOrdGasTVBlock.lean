import Uniform2754HighSourceOrderedEventOrdGasTVExplicit
/-!
The block gas total of Dan's 4-state step (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`blkU v st c n` is the state after `n` sites of a block of available sites, started from `absent` (`tvRun` of the constant step `tvDan v st c`);
`blkZ n` = absent + unpaired + satisfied (the closing vector, pending forbidden); `blkW n` = pending + satisfied.
Exact recurrences: `Z (m+2) = Z (m+1) + v Z m + c W (m+1)`, `W (m+2) = c W (m+1) + st Z m`.
The differences `D n = lam Z n - Z (n+1)` and `E n = lam W n - W (n+1)` satisfy, for ANY `lam`,
`D (n+1) = D n + c E n + v D (n-1)` and `E (n+1) = c E n + st D (n-1)`; so nonnegativity of three starting values propagates (no eigenvalues).
* `blk_R1` : `Z (m+2) <= lam * Z (m+1)` for all `m` (R1 of Dan: `z (n+1) <= Lam z n` for `n >= 1`), from `1 + v <= lam`, `1 + c <= lam`,
  `1 + 2 v + c st <= lam (1 + v)` (the three initial inequalities; they hold for the Perron root), `v, st, c >= 0`.
* `blk_R2` : `Z 1 = 1 + v`.  `blk_z_le` : `Z (m+1) <= (1 + v) lam^m`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def blkU (v st c : ℚ) (n : ℕ) : Fin 4 → ℚ := tvRun (fun _ => tvDan v st c) ![1, 0, 0, 0] n
def blkZ (v st c : ℚ) (n : ℕ) : ℚ := blkU v st c n 0 + blkU v st c n 1 + blkU v st c n 3
def blkW (v st c : ℚ) (n : ℕ) : ℚ := blkU v st c n 2 + blkU v st c n 3

theorem blkU_succ0 (v st c : ℚ) (n : ℕ) : blkU v st c (n + 1) 0 = blkZ v st c n := by
  simp [blkU, blkZ, tvRun, tvApp, tvDan, Fin.sum_univ_four]

theorem blkU_succ1 (v st c : ℚ) (n : ℕ) : blkU v st c (n + 1) 1 = v * blkU v st c n 0 := by
  simp [blkU, tvRun, tvApp, tvDan, Fin.sum_univ_four]

theorem blkU_succ2 (v st c : ℚ) (n : ℕ) : blkU v st c (n + 1) 2 = st * blkU v st c n 0 := by
  simp [blkU, tvRun, tvApp, tvDan, Fin.sum_univ_four]

theorem blkU_succ3 (v st c : ℚ) (n : ℕ) : blkU v st c (n + 1) 3 = c * blkW v st c n := by
  simp [blkU, blkW, tvRun, tvApp, tvDan, Fin.sum_univ_four]; ring

theorem blkZ_zero (v st c : ℚ) : blkZ v st c 0 = 1 := by
  simp [blkZ, blkU, tvRun]

theorem blkW_zero (v st c : ℚ) : blkW v st c 0 = 0 := by
  simp [blkW, blkU, tvRun]

theorem blkZ_rec (v st c : ℚ) (m : ℕ) :
    blkZ v st c (m + 2) = blkZ v st c (m + 1) + v * blkZ v st c m + c * blkW v st c (m + 1) := by
  have h : blkZ v st c (m + 2) = blkU v st c (m + 1 + 1) 0 + blkU v st c (m + 1 + 1) 1 +
      blkU v st c (m + 1 + 1) 3 := rfl
  rw [h, blkU_succ0 v st c (m + 1), blkU_succ1 v st c (m + 1), blkU_succ3 v st c (m + 1),
    blkU_succ0 v st c m]

theorem blkW_rec (v st c : ℚ) (m : ℕ) :
    blkW v st c (m + 2) = c * blkW v st c (m + 1) + st * blkZ v st c m := by
  have h : blkW v st c (m + 2) = blkU v st c (m + 1 + 1) 2 + blkU v st c (m + 1 + 1) 3 := rfl
  rw [h, blkU_succ2 v st c (m + 1), blkU_succ3 v st c (m + 1), blkU_succ0 v st c m]
  ring

theorem blk_R2 (v st c : ℚ) : blkZ v st c 1 = 1 + v := by
  simp [blkZ, blkU, tvRun, tvApp, tvDan, Fin.sum_univ_four]

theorem blkW_one (v st c : ℚ) : blkW v st c 1 = st := by
  simp [blkW, blkU, tvRun, tvApp, tvDan, Fin.sum_univ_four]

theorem blk_R1 {v st c lam : ℚ} (hv : 0 ≤ v) (hst : 0 ≤ st) (hc : 0 ≤ c)
    (hD0 : 1 + v ≤ lam) (hE1 : 1 + c ≤ lam) (hD1 : 1 + 2 * v + c * st ≤ lam * (1 + v)) :
    ∀ m : ℕ, 0 ≤ lam * blkZ v st c m - blkZ v st c (m + 1) ∧
      0 ≤ lam * blkZ v st c (m + 1) - blkZ v st c (m + 2) ∧
      0 ≤ lam * blkW v st c (m + 1) - blkW v st c (m + 2) := by
  have z0 := blkZ_zero v st c
  have z1 := blk_R2 v st c
  have w1 := blkW_one v st c
  have z2 : blkZ v st c 2 = blkZ v st c 1 + v * blkZ v st c 0 + c * blkW v st c 1 :=
    blkZ_rec v st c 0
  have w2 : blkW v st c 2 = c * blkW v st c 1 + st * blkZ v st c 0 := blkW_rec v st c 0
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ lam * blkZ v st c 0 - blkZ v st c 1
      rw [z0, z1]; linarith
    · show 0 ≤ lam * blkZ v st c 1 - blkZ v st c 2
      rw [z2, z1, z0, w1]; nlinarith
    · show 0 ≤ lam * blkW v st c 1 - blkW v st c 2
      rw [w2, w1, z0]; nlinarith [mul_nonneg hst (sub_nonneg.mpr hE1)]
  | succ m ih =>
    obtain ⟨hDm, hD1', hE1'⟩ := ih
    have hD1'' : 0 ≤ lam * blkZ v st c (m + 1) - blkZ v st c (m + 1 + 1) := hD1'
    have hE1'' : 0 ≤ lam * blkW v st c (m + 1) - blkW v st c (m + 1 + 1) := hE1'
    have hDm' : 0 ≤ lam * blkZ v st c m - blkZ v st c (m + 1) := hDm
    have e1 : blkZ v st c (m + 1 + 1) =
        blkZ v st c (m + 1) + v * blkZ v st c m + c * blkW v st c (m + 1) := blkZ_rec v st c m
    have e2 : blkW v st c (m + 1 + 1) = c * blkW v st c (m + 1) + st * blkZ v st c m :=
      blkW_rec v st c m
    have e3 : blkZ v st c (m + 1 + 1 + 1) = blkZ v st c (m + 1 + 1) + v * blkZ v st c (m + 1) +
        c * blkW v st c (m + 1 + 1) := blkZ_rec v st c (m + 1)
    have e4 : blkW v st c (m + 1 + 1 + 1) =
        c * blkW v st c (m + 1 + 1) + st * blkZ v st c (m + 1) := blkW_rec v st c (m + 1)
    have kD : lam * blkZ v st c (m + 1 + 1) - blkZ v st c (m + 1 + 1 + 1) =
        (lam * blkZ v st c (m + 1) - blkZ v st c (m + 1 + 1)) +
          c * (lam * blkW v st c (m + 1) - blkW v st c (m + 1 + 1)) +
          v * (lam * blkZ v st c m - blkZ v st c (m + 1)) := by
      linear_combination (-1 : ℚ) * e3 + lam * e1
    have kE : lam * blkW v st c (m + 1 + 1) - blkW v st c (m + 1 + 1 + 1) =
        c * (lam * blkW v st c (m + 1) - blkW v st c (m + 1 + 1)) +
          st * (lam * blkZ v st c m - blkZ v st c (m + 1)) := by
      linear_combination (-1 : ℚ) * e4 + lam * e2
    refine ⟨hD1'', ?_, ?_⟩
    · show 0 ≤ lam * blkZ v st c (m + 1 + 1) - blkZ v st c (m + 1 + 1 + 1)
      rw [kD]
      have := mul_nonneg hc hE1''
      have := mul_nonneg hv hDm'
      linarith
    · show 0 ≤ lam * blkW v st c (m + 1 + 1) - blkW v st c (m + 1 + 1 + 1)
      rw [kE]
      have := mul_nonneg hc hE1''
      have := mul_nonneg hst hDm'
      linarith

theorem blk_R1' {v st c lam : ℚ} (hv : 0 ≤ v) (hst : 0 ≤ st) (hc : 0 ≤ c)
    (hD0 : 1 + v ≤ lam) (hE1 : 1 + c ≤ lam) (hD1 : 1 + 2 * v + c * st ≤ lam * (1 + v)) (m : ℕ) :
    blkZ v st c (m + 2) ≤ lam * blkZ v st c (m + 1) := by
  have := (blk_R1 hv hst hc hD0 hE1 hD1 m).2.1
  linarith

theorem blk_z_le {v st c lam : ℚ} (hv : 0 ≤ v) (hst : 0 ≤ st) (hc : 0 ≤ c)
    (hD0 : 1 + v ≤ lam) (hE1 : 1 + c ≤ lam) (hD1 : 1 + 2 * v + c * st ≤ lam * (1 + v)) (m : ℕ) :
    blkZ v st c (m + 1) ≤ (1 + v) * lam ^ m := by
  have hl : 0 ≤ lam := by linarith
  induction m with
  | zero => rw [blk_R2]; simp
  | succ m ih =>
    calc blkZ v st c (m + 1 + 1) ≤ lam * blkZ v st c (m + 1) := blk_R1' hv hst hc hD0 hE1 hD1 m
      _ ≤ lam * ((1 + v) * lam ^ m) := mul_le_mul_of_nonneg_left ih hl
      _ = (1 + v) * lam ^ (m + 1) := by ring

#print axioms blk_R1
#print axioms blk_z_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
