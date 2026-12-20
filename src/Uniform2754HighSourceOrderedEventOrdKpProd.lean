import Uniform2754HighSourceOrderedEventOrdDoubledShape
/-!
The Kp chain product (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdDoubledShape (`prod_range_rev`, `kapD10/16`, `hf1_K4s10/16`, `certTblK4s10/16`; stacked on OrdCertTableK4).
`kpProdK4 tb L` (Dan's shape) is the product over `i < L` of `tb.f (39, min (L - 1 - i) 12)`: the Kp kinds counting down to `Kp_0` at the
cut-adjacent site.  `kpProdK4_eq` reverses it to `kpBlock tb L = prod_{e < L} f (Kp, min e 12)`.
Bounds: `kpProdK4_le10/16` for `2 <= L`: `<= 6.35 * kappa_s^(L-2)` (s10, numerics max 6.339 at L = 4), `5.03 * kappa_s^(L-2)` (s16, numerics max 5.023 at L = 2);
`kpProdK4_one10/16` for `L = 1`: `f (Kp, 0) <= 1.46` (s10, value 1.4556), `1.40` (s16, value 1.3956).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

def kpF (tb : CertTable TyK4) (e : ℕ) : ℚ := tb.f ((39 : Fin 42), ⟨min e 12, by omega⟩)

def kpBlock (tb : CertTable TyK4) (L : ℕ) : ℚ := ((List.range L).map (kpF tb)).prod

def kpProdK4 (tb : CertTable TyK4) (L : ℕ) : ℚ :=
  ((List.range L).map (fun i => tb.f ((39 : Fin 42), ⟨min (L - 1 - i) 12, by omega⟩))).prod

theorem kpBlock_succ (tb : CertTable TyK4) (L : ℕ) : kpBlock tb (L + 1) = kpBlock tb L * kpF tb L := by
  unfold kpBlock
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

theorem kpProdK4_eq (tb : CertTable TyK4) (L : ℕ) : kpProdK4 tb L = kpBlock tb L := by
  have h := prod_range_rev L (kpF tb)
  unfold kpProdK4 kpBlock
  exact h

theorem kpBlock_deep (tb : CertTable TyK4) (hf : ∀ t, 1 ≤ tb.f t) (kap : ℚ)
    (h12 : tb.f ((39 : Fin 42), ⟨12, by omega⟩) ≤ kap) (n : ℕ) :
    kpBlock tb (12 + n) ≤ kpBlock tb 12 * kap ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk0 : (0 : ℚ) ≤ tb.f ((39 : Fin 42), ⟨12, by omega⟩) := le_trans zero_le_one (hf _)
    have hkap : (0 : ℚ) ≤ kap := le_trans hk0 h12
    have hP0 : (0 : ℚ) ≤ kpBlock tb 12 := by
      unfold kpBlock
      apply List.prod_nonneg
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
      exact le_trans zero_le_one (hf _)
    have e : (⟨min (12 + n) 12, by omega⟩ : Fin 13) = ⟨12, by omega⟩ := Fin.ext (by show min (12 + n) 12 = 12; omega)
    have hF : kpF tb (12 + n) = tb.f ((39 : Fin 42), ⟨12, by omega⟩) := by
      unfold kpF
      rw [e]
    rw [show 12 + (n + 1) = (12 + n) + 1 from rfl, kpBlock_succ, hF]
    have hB0 : (0 : ℚ) ≤ kpBlock tb 12 * kap ^ n := mul_nonneg hP0 (pow_nonneg hkap n)
    calc kpBlock tb (12 + n) * tb.f ((39 : Fin 42), ⟨12, by omega⟩)
        ≤ (kpBlock tb 12 * kap ^ n) * kap := mul_le_mul ih h12 hk0 hB0
      _ = kpBlock tb 12 * kap ^ (n + 1) := by ring

theorem kpSmall10 : ∀ L : Fin 12, 2 ≤ L.val → kpBlock certTblK4s10 L.val ≤ (635 / 100 : ℚ) * kapD10 ^ (L.val - 2) := by
  decide +kernel

theorem kpBase10 : kpBlock certTblK4s10 12 ≤ (635 / 100 : ℚ) * kapD10 ^ 10 := by
  decide +kernel

theorem kpTail10 : certTblK4s10.f ((39 : Fin 42), ⟨12, by omega⟩) ≤ kapD10 := by
  decide +kernel

theorem kpBlock_le10 (L : ℕ) (hL : 2 ≤ L) : kpBlock certTblK4s10 L ≤ (635 / 100 : ℚ) * kapD10 ^ (L - 2) := by
  by_cases h : L < 12
  · exact kpSmall10 ⟨L, h⟩ hL
  · obtain ⟨n, rfl⟩ : ∃ n, L = 12 + n := ⟨L - 12, by omega⟩
    have hkap : (0 : ℚ) < kapD10 := by unfold kapD10; norm_num
    have h1 := kpBlock_deep certTblK4s10 hf1_K4s10 kapD10 kpTail10 n
    calc kpBlock certTblK4s10 (12 + n) ≤ kpBlock certTblK4s10 12 * kapD10 ^ n := h1
      _ ≤ ((635 / 100 : ℚ) * kapD10 ^ 10) * kapD10 ^ n :=
          mul_le_mul_of_nonneg_right kpBase10 (pow_nonneg hkap.le n)
      _ = (635 / 100 : ℚ) * kapD10 ^ (12 + n - 2) := by
          rw [show 12 + n - 2 = 10 + n by omega, pow_add]; ring

/-- Kp chain of `L >= 2` sites (s10), counting down to `Kp_0` at the cut-adjacent site. -/
theorem kpProdK4_le10 (L : ℕ) (hL : 2 ≤ L) : kpProdK4 certTblK4s10 L ≤ (635 / 100 : ℚ) * kapD10 ^ (L - 2) := by
  rw [kpProdK4_eq]
  exact kpBlock_le10 L hL

theorem kpProdK4_one10 : kpProdK4 certTblK4s10 1 ≤ (146 / 100 : ℚ) := by
  decide +kernel

theorem kpSmall16 : ∀ L : Fin 12, 2 ≤ L.val → kpBlock certTblK4s16 L.val ≤ (503 / 100 : ℚ) * kapD16 ^ (L.val - 2) := by
  decide +kernel

theorem kpBase16 : kpBlock certTblK4s16 12 ≤ (503 / 100 : ℚ) * kapD16 ^ 10 := by
  decide +kernel

theorem kpTail16 : certTblK4s16.f ((39 : Fin 42), ⟨12, by omega⟩) ≤ kapD16 := by
  decide +kernel

theorem kpBlock_le16 (L : ℕ) (hL : 2 ≤ L) : kpBlock certTblK4s16 L ≤ (503 / 100 : ℚ) * kapD16 ^ (L - 2) := by
  by_cases h : L < 12
  · exact kpSmall16 ⟨L, h⟩ hL
  · obtain ⟨n, rfl⟩ : ∃ n, L = 12 + n := ⟨L - 12, by omega⟩
    have hkap : (0 : ℚ) < kapD16 := by unfold kapD16; norm_num
    have h1 := kpBlock_deep certTblK4s16 hf1_K4s16 kapD16 kpTail16 n
    calc kpBlock certTblK4s16 (12 + n) ≤ kpBlock certTblK4s16 12 * kapD16 ^ n := h1
      _ ≤ ((503 / 100 : ℚ) * kapD16 ^ 10) * kapD16 ^ n :=
          mul_le_mul_of_nonneg_right kpBase16 (pow_nonneg hkap.le n)
      _ = (503 / 100 : ℚ) * kapD16 ^ (12 + n - 2) := by
          rw [show 12 + n - 2 = 10 + n by omega, pow_add]; ring

/-- Kp chain of `L >= 2` sites (s16), counting down to `Kp_0` at the cut-adjacent site. -/
theorem kpProdK4_le16 (L : ℕ) (hL : 2 ≤ L) : kpProdK4 certTblK4s16 L ≤ (503 / 100 : ℚ) * kapD16 ^ (L - 2) := by
  rw [kpProdK4_eq]
  exact kpBlock_le16 L hL

theorem kpProdK4_one16 : kpProdK4 certTblK4s16 1 ≤ (140 / 100 : ℚ) := by
  decide +kernel

#print axioms kpBlock_succ
#print axioms kpProdK4_eq
#print axioms kpBlock_deep
#print axioms kpSmall10
#print axioms kpBase10
#print axioms kpTail10
#print axioms kpBlock_le10
#print axioms kpProdK4_le10
#print axioms kpProdK4_one10
#print axioms kpSmall16
#print axioms kpBase16
#print axioms kpTail16
#print axioms kpBlock_le16
#print axioms kpProdK4_le16
#print axioms kpProdK4_one16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
