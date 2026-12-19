import Uniform2754HighSourceOrderedEventOrdGasTVGeom
/-!
One bundled per-date hypothesis for the gas bounds (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`GasOK v st c lam` : `v, st, c >= 0`, `c < lam`, the six rational inequalities
`hbd : (1+c)(lam-c) <= 1+v`, `hD1 : 1 + 2v + c st <= lam (1+v)`, `hchar2 : c st <= (lam^2 - lam - v)(lam - c)` (characteristic inequality),
`hR3`, `hR4`, `hW4` (explicit polynomial base checks for the two-root-kids block).  All decidable by `norm_num` for numeric `v, st, c, lam`.
Consequences: `GasOK.z_le` (`Z (m+1) <= (1+v) lam^m`), `GasOK.roots_le` (`Z (m+3) <= (1+v)^2 lam^(m+1)`), `GasOK.test` (explicit test vector of `tvDan`),
`GasOK.run` (`n` Dan steps bounded by `lam^n` times the vector-weighted start).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

structure GasOK (v st c lam : ℚ) : Prop where
  hv : 0 ≤ v
  hst : 0 ≤ st
  hc : 0 ≤ c
  hlc : c < lam
  hbd : (1 + c) * (lam - c) ≤ 1 + v
  hD1 : 1 + 2 * v + c * st ≤ lam * (1 + v)
  hchar2 : c * st ≤ (lam ^ 2 - lam - v) * (lam - c)
  hR3 : 1 + 3 * v + v ^ 2 + 2 * c * st + c ^ 2 * st ≤ (1 + v) ^ 2 * lam
  hR4 : 1 + 4 * v + 3 * v ^ 2 + 3 * c * st + 2 * c ^ 2 * st + c ^ 3 * st + 2 * c * v * st ≤
    (1 + v) ^ 2 * lam ^ 2
  hW4 : st * (1 + 2 * v + c + c * v + c ^ 2 + c ^ 3 + c * st) * (lam - c) ≤ st * (1 + v) ^ 2 * lam

theorem GasOK.hchar {v st c lam : ℚ} (h : GasOK v st c lam) :
    1 + v / lam + st * c / (lam * (lam - c)) ≤ lam := by
  have hl : 0 < lam := lt_of_le_of_lt h.hc h.hlc
  have hd : 0 < lam - c := sub_pos.mpr h.hlc
  have e : 1 + v / lam + st * c / (lam * (lam - c)) =
      (lam * (lam - c) + v * (lam - c) + st * c) / (lam * (lam - c)) := by
    field_simp
  rw [e, div_le_iff₀ (mul_pos hl hd)]
  nlinarith [h.hchar2]

theorem GasOK.test {v st c lam : ℚ} (h : GasOK v st c lam) :
    ∀ j, ∑ k, tvVec c lam k * tvDan v st c k j ≤ lam * tvVec c lam j :=
  tvDan_explicit h.hc h.hlc h.hchar

theorem GasOK.z_le {v st c lam : ℚ} (h : GasOK v st c lam) (m : ℕ) :
    blkZ v st c (m + 1) ≤ (1 + v) * lam ^ m :=
  blk2_z_le h.hv h.hst h.hc h.hlc h.hbd h.hD1 h.hchar2 m

theorem GasOK.roots_le {v st c lam : ℚ} (h : GasOK v st c lam) (m : ℕ) :
    blkZ v st c (m + 3) ≤ (1 + v) ^ 2 * lam ^ (m + 1) :=
  blk2_roots_le h.hv h.hst h.hc h.hlc h.hchar2 h.hR3 h.hR4 h.hW4 m

theorem GasOK.run {v s : ℕ → ℚ} {c lam : ℚ} {u0 : Fin 4 → ℚ}
    (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, 0 ≤ s i) (hc : 0 ≤ c) (hlc : c < lam)
    (hchar : ∀ i, 1 + v i / lam + s i * c / (lam * (lam - c)) ≤ lam)
    (hu0 : ∀ j, 0 ≤ u0 j) (n : ℕ) :
    tvDot (tvVec c lam) (tvRun (fun i => tvDan (v i) (s i) c) u0 n) ≤
      lam ^ n * tvDot (tvVec c lam) u0 :=
  (tvDan_run_explicit hv hs hc hlc hchar hu0 n).2

#print axioms GasOK.test
#print axioms GasOK.z_le
#print axioms GasOK.roots_le
#print axioms GasOK.run
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
