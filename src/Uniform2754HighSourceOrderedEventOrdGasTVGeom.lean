import Uniform2754HighSourceOrderedEventOrdGasTVRoots
/-!
Geometric bounds for the block gas total from the characteristic inequality (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

Replaces the use of `blk_R1`-type lemmas, whose side condition `1 + c <= lam` fails at the real rates (`c` is about `lam`).
`blk_geom` : a three-term geometric induction on `(Z n, Z (n+1), W (n+1))` against `(A lam^n, A lam^(n+1), beta lam^(n+1))`;
`blk_geom_char` : with `beta = st A / (lam (lam - c))` the two step inequalities follow from the characteristic inequality
`c st <= (lam^2 - lam - v) (lam - c)` alone, so only the finite base checks remain.
`blk2_z_le` : `Z (m+1) <= (1+v) lam^m` (a root kid at one end of the block) from `hD1 : 1 + 2 v + c st <= lam (1 + v)` and `hbd : (1 + c)(lam - c) <= 1 + v`.
`blk2_roots_le` : `Z (m+3) <= (1+v)^2 lam^(m+1)` (both root kids) from explicit base checks `hR3`, `hR4`, `hW4`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem blk_Z2 (v st c : ℚ) : blkZ v st c 2 = 1 + 2 * v + c * st := by
  have e0 : blkZ v st c 2 = blkZ v st c 1 + v * blkZ v st c 0 + c * blkW v st c 1 := blkZ_rec v st c 0
  rw [e0, blk_R2, blkW_one, blkZ_zero]
  ring

theorem blk_W2 (v st c : ℚ) : blkW v st c 2 = st * (1 + c) := by
  have f : blkW v st c 2 = c * blkW v st c 1 + st * blkZ v st c 0 := blkW_rec v st c 0
  rw [f, blkW_one, blkZ_zero]
  ring

theorem blk_W3 (v st c : ℚ) : blkW v st c 3 = st * (1 + v + c + c ^ 2) := by
  have f : blkW v st c 3 = c * blkW v st c 2 + st * blkZ v st c 1 := blkW_rec v st c 1
  rw [f, blk_W2, blk_R2]
  ring

theorem blk_Z4 (v st c : ℚ) :
    blkZ v st c 4 = 1 + 4 * v + 3 * v ^ 2 + 3 * c * st + 2 * c ^ 2 * st + c ^ 3 * st + 2 * c * v * st := by
  have e : blkZ v st c 4 = blkZ v st c 3 + v * blkZ v st c 2 + c * blkW v st c 3 :=
    blkZ_rec v st c 2
  rw [e, blk_Z3, blk_Z2, blk_W3]
  ring

theorem blk_W4 (v st c : ℚ) :
    blkW v st c 4 = st * (1 + 2 * v + c + c * v + c ^ 2 + c ^ 3 + c * st) := by
  have f : blkW v st c 4 = c * blkW v st c 3 + st * blkZ v st c 2 := blkW_rec v st c 2
  rw [f, blk_W3, blk_Z2]
  ring

theorem blk_geom {v st c lam A β : ℚ} (hv : 0 ≤ v) (hst : 0 ≤ st) (hc : 0 ≤ c) (hl : 0 ≤ lam)
    (k : ℕ) (hZk : blkZ v st c k ≤ A * lam ^ k) (hZk1 : blkZ v st c (k + 1) ≤ A * lam ^ (k + 1))
    (hWk1 : blkW v st c (k + 1) ≤ β * lam ^ (k + 1))
    (hsZ : A * lam + v * A + c * β * lam ≤ A * lam ^ 2) (hsW : c * β * lam + st * A ≤ β * lam ^ 2) :
    ∀ m : ℕ, blkZ v st c (k + m) ≤ A * lam ^ (k + m) ∧
      blkZ v st c (k + m + 1) ≤ A * lam ^ (k + m + 1) ∧
      blkW v st c (k + m + 1) ≤ β * lam ^ (k + m + 1) := by
  intro m
  induction m with
  | zero => exact ⟨hZk, hZk1, hWk1⟩
  | succ m ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hz : blkZ v st c (k + m + 2) = blkZ v st c (k + m + 1) + v * blkZ v st c (k + m) +
        c * blkW v st c (k + m + 1) := blkZ_rec v st c (k + m)
    have hw : blkW v st c (k + m + 2) = c * blkW v st c (k + m + 1) + st * blkZ v st c (k + m) :=
      blkW_rec v st c (k + m)
    refine ⟨h1, ?_, ?_⟩
    · show blkZ v st c (k + m + 2) ≤ A * lam ^ (k + m + 2)
      rw [hz]
      calc blkZ v st c (k + m + 1) + v * blkZ v st c (k + m) + c * blkW v st c (k + m + 1)
          ≤ A * lam ^ (k + m + 1) + v * (A * lam ^ (k + m)) + c * (β * lam ^ (k + m + 1)) :=
            add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h0 hv))
              (mul_le_mul_of_nonneg_left h2 hc)
        _ = lam ^ (k + m) * (A * lam + v * A + c * β * lam) := by ring
        _ ≤ lam ^ (k + m) * (A * lam ^ 2) := mul_le_mul_of_nonneg_left hsZ (pow_nonneg hl _)
        _ = A * lam ^ (k + m + 2) := by ring
    · show blkW v st c (k + m + 2) ≤ β * lam ^ (k + m + 2)
      rw [hw]
      calc c * blkW v st c (k + m + 1) + st * blkZ v st c (k + m)
          ≤ c * (β * lam ^ (k + m + 1)) + st * (A * lam ^ (k + m)) :=
            add_le_add (mul_le_mul_of_nonneg_left h2 hc) (mul_le_mul_of_nonneg_left h0 hst)
        _ = lam ^ (k + m) * (c * β * lam + st * A) := by ring
        _ ≤ lam ^ (k + m) * (β * lam ^ 2) := mul_le_mul_of_nonneg_left hsW (pow_nonneg hl _)
        _ = β * lam ^ (k + m + 2) := by ring

theorem blk_geom_char {v st c lam A : ℚ} (hv : 0 ≤ v) (hst : 0 ≤ st) (hc : 0 ≤ c) (hlc : c < lam)
    (hA : 0 ≤ A) (hchar2 : c * st ≤ (lam ^ 2 - lam - v) * (lam - c)) (k : ℕ)
    (hZk : blkZ v st c k ≤ A * lam ^ k) (hZk1 : blkZ v st c (k + 1) ≤ A * lam ^ (k + 1))
    (hWk1 : blkW v st c (k + 1) ≤ st * A / (lam * (lam - c)) * lam ^ (k + 1)) (m : ℕ) :
    blkZ v st c (k + m) ≤ A * lam ^ (k + m) := by
  have hl : 0 < lam := lt_of_le_of_lt hc hlc
  have hd : 0 < lam - c := sub_pos.mpr hlc
  have hβ : st * A / (lam * (lam - c)) * (lam * (lam - c)) = st * A :=
    div_mul_cancel₀ _ (mul_pos hl hd).ne'
  have hβ0 : 0 ≤ st * A / (lam * (lam - c)) := div_nonneg (mul_nonneg hst hA) (mul_pos hl hd).le
  set β := st * A / (lam * (lam - c)) with hβdef
  have hsW : c * β * lam + st * A ≤ β * lam ^ 2 := by
    nlinarith [hβ]
  have hsZ : A * lam + v * A + c * β * lam ≤ A * lam ^ 2 := by
    have h1 : c * β * lam * (lam - c) = c * st * A := by
      have : c * β * lam * (lam - c) = c * (β * (lam * (lam - c))) := by ring
      rw [this, hβ]; ring
    have h2 : c * st * A ≤ (A * lam ^ 2 - A * lam - v * A) * (lam - c) := by
      nlinarith [mul_le_mul_of_nonneg_left hchar2 hA]
    have h3 : c * β * lam * (lam - c) ≤ (A * lam ^ 2 - A * lam - v * A) * (lam - c) := by
      rw [h1]; exact h2
    have h4 := le_of_mul_le_mul_right h3 hd
    linarith
  exact (blk_geom hv hst hc hl.le k hZk hZk1 hWk1 hsZ hsW m).1

theorem blk2_z_le {v st c lam : ℚ} (hv : 0 ≤ v) (hst : 0 ≤ st) (hc : 0 ≤ c) (hlc : c < lam)
    (hbd : (1 + c) * (lam - c) ≤ 1 + v) (hD1 : 1 + 2 * v + c * st ≤ lam * (1 + v))
    (hchar2 : c * st ≤ (lam ^ 2 - lam - v) * (lam - c)) (m : ℕ) :
    blkZ v st c (m + 1) ≤ (1 + v) * lam ^ m := by
  have hl : 0 < lam := lt_of_le_of_lt hc hlc
  have hlne : lam ≠ 0 := hl.ne'
  have hd : 0 < lam - c := sub_pos.mpr hlc
  have hA : 0 ≤ (1 + v) / lam := div_nonneg (by linarith) hl.le
  have h := blk_geom_char (A := (1 + v) / lam) hv hst hc hlc hA hchar2 1 ?_ ?_ ?_ m
  · have e : (1 + v) / lam * lam ^ (1 + m) = (1 + v) * lam ^ m := by
      rw [pow_add, pow_one]; field_simp <;> ring
    rw [e] at h
    rw [Nat.add_comm m 1]
    exact h
  · exact le_of_eq (by rw [blk_R2, pow_one, div_mul_cancel₀ _ hlne])
  · show blkZ v st c 2 ≤ (1 + v) / lam * lam ^ (1 + 1)
    have e : (1 + v) / lam * lam ^ (1 + 1) = (1 + v) * lam := by
      field_simp <;> ring
    rw [e, blk_Z2]
    linarith
  · show blkW v st c 2 ≤ st * ((1 + v) / lam) / (lam * (lam - c)) * lam ^ (1 + 1)
    have e : st * ((1 + v) / lam) / (lam * (lam - c)) * lam ^ (1 + 1) = st * (1 + v) / (lam - c) := by
      field_simp <;> ring
    rw [e, blk_W2, le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hbd hst]

theorem blk2_roots_le {v st c lam : ℚ} (hv : 0 ≤ v) (hst : 0 ≤ st) (hc : 0 ≤ c) (hlc : c < lam)
    (hchar2 : c * st ≤ (lam ^ 2 - lam - v) * (lam - c))
    (hR3 : 1 + 3 * v + v ^ 2 + 2 * c * st + c ^ 2 * st ≤ (1 + v) ^ 2 * lam)
    (hR4 : 1 + 4 * v + 3 * v ^ 2 + 3 * c * st + 2 * c ^ 2 * st + c ^ 3 * st + 2 * c * v * st ≤
      (1 + v) ^ 2 * lam ^ 2)
    (hW4 : st * (1 + 2 * v + c + c * v + c ^ 2 + c ^ 3 + c * st) * (lam - c) ≤ st * (1 + v) ^ 2 * lam)
    (m : ℕ) : blkZ v st c (m + 3) ≤ (1 + v) ^ 2 * lam ^ (m + 1) := by
  have hl : 0 < lam := lt_of_le_of_lt hc hlc
  have hlne : lam ≠ 0 := hl.ne'
  have hd : 0 < lam - c := sub_pos.mpr hlc
  have hA : 0 ≤ (1 + v) ^ 2 / lam ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := blk_geom_char (A := (1 + v) ^ 2 / lam ^ 2) hv hst hc hlc hA hchar2 3 ?_ ?_ ?_ m
  · have e : (1 + v) ^ 2 / lam ^ 2 * lam ^ (3 + m) = (1 + v) ^ 2 * lam ^ (m + 1) := by
      rw [pow_add]; field_simp <;> ring
    rw [e] at h
    rw [Nat.add_comm m 3]
    exact h
  · have e : (1 + v) ^ 2 / lam ^ 2 * lam ^ 3 = (1 + v) ^ 2 * lam := by field_simp <;> ring
    rw [e, blk_Z3]
    exact hR3
  · show blkZ v st c 4 ≤ (1 + v) ^ 2 / lam ^ 2 * lam ^ (3 + 1)
    have e : (1 + v) ^ 2 / lam ^ 2 * lam ^ (3 + 1) = (1 + v) ^ 2 * lam ^ 2 := by field_simp <;> ring
    rw [e, blk_Z4]
    exact hR4
  · show blkW v st c 4 ≤ st * ((1 + v) ^ 2 / lam ^ 2) / (lam * (lam - c)) * lam ^ (3 + 1)
    have e : st * ((1 + v) ^ 2 / lam ^ 2) / (lam * (lam - c)) * lam ^ (3 + 1) =
        st * (1 + v) ^ 2 * lam / (lam - c) := by
      field_simp <;> ring
    rw [e, blk_W4, le_div_iff₀ hd]
    exact hW4

#print axioms blk2_z_le
#print axioms blk2_roots_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
