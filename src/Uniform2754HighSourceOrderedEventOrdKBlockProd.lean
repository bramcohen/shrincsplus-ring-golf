import Uniform2754HighSourceOrderedEventOrdCertTableK3
/-!
The transient column and the K block product of the K3 table against `kappa_s` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.
Additive, new names.  Imports OrdCertTableK3 (stacked on branch bramcohen/amine-s1-OrdCertTableK3).  Check by `decide +kernel`.

`kapK10 = 5.394903106`, `kapK16 = 4.702557612` (`kappa_s` at s10 and s16).  `f_K(e)` is the `f` of the K column of depth `e`.
* `fK_ratio_le10/16`: `f_K(e) <= kappa_s (1 + delta)` for every `e` with `delta = 0.0083` (s10), `0.0056` (s16): the worst columns are `e = 2, 3`.
* `fK_ratio_tail10/16`: for `e >= 4`, `f_K(e) <= kappa_s (1 - 0.0006)` (s10), `(1 - 0.0008)` (s16); the fixed point has `f_K(12) / kappa_s = 0.99777` (s10), `0.99730` (s16).
* `blockProdK3 tb L = prod_{d < L} f_K(min d 12)`: the certificate product over a K block of `L` kid sites (depths `L-1, ..., 0`, capped at 12).
  `blockProdK3_le10/16`: for `L >= 2`, `blockProdK3 L <= 3.47 * kappa_s^(L-2)` (s10), `2.82 * kappa_s^(L-2)` (s16); with the factor `36` of the two
  interleaved runs (`Lam` twice) and the BK site before the block this is the ratio `0.0962` (s10), `0.0782` (s16) of the accounting.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

def kapK10 : ℚ := 5394903106 / 1000000000
def kapK16 : ℚ := 4702557612 / 1000000000

/-- The `f` of the K column of depth `min d 12`. -/
def fKd (tb : CertTable TyK3) (d : ℕ) : ℚ := tb.f ((2 : Fin 40), ⟨min d 12, by omega⟩)

/-- The certificate product over a K block of `L` kid sites (depths `L-1, ..., 0`, capped at 12). -/
def blockProdK3 (tb : CertTable TyK3) (L : ℕ) : ℚ := ((List.range L).map (fKd tb)).prod

theorem blockProdK3_succ (tb : CertTable TyK3) (L : ℕ) :
    blockProdK3 tb (L + 1) = blockProdK3 tb L * fKd tb L := by
  unfold blockProdK3
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

theorem fKd_of_le (tb : CertTable TyK3) (d : ℕ) (h : 12 ≤ d) : fKd tb d = tb.f ((2 : Fin 40), ⟨12, by omega⟩) := by
  unfold fKd
  have h2 : (⟨min d 12, by omega⟩ : Fin 13) = ⟨12, by omega⟩ := Fin.ext (by show min d 12 = 12; omega)
  rw [h2]

/-- Every K column has `f <= kappa_s (1 + delta)` (s10). -/
theorem fK_ratio_le10 : ∀ e : Fin 13, certTblK3s10.f ((2 : Fin 40), e) ≤ kapK10 * (1 + (83 / 10000 : ℚ)) := by decide +kernel
/-- The same at s16. -/
theorem fK_ratio_le16 : ∀ e : Fin 13, certTblK3s16.f ((2 : Fin 40), e) ≤ kapK16 * (1 + (7 / 1250 : ℚ)) := by decide +kernel
/-- From depth 4 on, `f <= kappa_s (1 - tau)` (s10). -/
theorem fK_ratio_tail10 : ∀ e : Fin 13, 4 ≤ e.val → certTblK3s10.f ((2 : Fin 40), e) ≤ kapK10 * (1 - (3 / 5000 : ℚ)) := by decide +kernel
/-- The same at s16. -/
theorem fK_ratio_tail16 : ∀ e : Fin 13, 4 ≤ e.val → certTblK3s16.f ((2 : Fin 40), e) ≤ kapK16 * (1 - (1 / 1250 : ℚ)) := by decide +kernel

theorem blockProdK3_small10 : ∀ L : Fin 12, 2 ≤ L.val → blockProdK3 certTblK3s10 L.val ≤ (347 / 100 : ℚ) * kapK10 ^ (L.val - 2) := by
  decide +kernel
theorem blockProdK3_small16 : ∀ L : Fin 12, 2 ≤ L.val → blockProdK3 certTblK3s16 L.val ≤ (141 / 50 : ℚ) * kapK16 ^ (L.val - 2) := by
  decide +kernel
theorem blockProdK3_base10 : blockProdK3 certTblK3s10 12 ≤ (347 / 100 : ℚ) * kapK10 ^ 10 := by decide +kernel
theorem blockProdK3_base16 : blockProdK3 certTblK3s16 12 ≤ (141 / 50 : ℚ) * kapK16 ^ 10 := by decide +kernel

theorem blockProdK3_ge10 (n : ℕ) : blockProdK3 certTblK3s10 (12 + n) ≤ (347 / 100 : ℚ) * kapK10 ^ (10 + n) := by
  induction n with
  | zero => simpa using blockProdK3_base10
  | succ n ih =>
    have h12 : certTblK3s10.f ((2 : Fin 40), ⟨12, by omega⟩) ≤ kapK10 := by
      have := fK_ratio_tail10 ⟨12, by omega⟩ (by show 4 ≤ 12; omega)
      have hk : (0 : ℚ) < kapK10 := by unfold kapK10; norm_num
      nlinarith
    have hf0 : (0 : ℚ) ≤ certTblK3s10.f ((2 : Fin 40), ⟨12, by omega⟩) := by
      have : (1 : ℚ) ≤ certTblK3s10.f ((2 : Fin 40), ⟨12, by omega⟩) := by decide +kernel
      linarith
    have hk0 : (0 : ℚ) ≤ (347 / 100 : ℚ) * kapK10 ^ (10 + n) := by unfold kapK10; positivity
    have hd : fKd certTblK3s10 (12 + n) = certTblK3s10.f ((2 : Fin 40), ⟨12, by omega⟩) := fKd_of_le _ _ (by omega)
    rw [show 12 + (n + 1) = (12 + n) + 1 by omega, blockProdK3_succ, hd]
    calc blockProdK3 certTblK3s10 (12 + n) * certTblK3s10.f ((2 : Fin 40), ⟨12, by omega⟩)
        ≤ ((347 / 100 : ℚ) * kapK10 ^ (10 + n)) * kapK10 := mul_le_mul ih h12 hf0 hk0
      _ = (347 / 100 : ℚ) * kapK10 ^ (10 + (n + 1)) := by ring

theorem blockProdK3_ge16 (n : ℕ) : blockProdK3 certTblK3s16 (12 + n) ≤ (141 / 50 : ℚ) * kapK16 ^ (10 + n) := by
  induction n with
  | zero => simpa using blockProdK3_base16
  | succ n ih =>
    have h12 : certTblK3s16.f ((2 : Fin 40), ⟨12, by omega⟩) ≤ kapK16 := by
      have := fK_ratio_tail16 ⟨12, by omega⟩ (by show 4 ≤ 12; omega)
      have hk : (0 : ℚ) < kapK16 := by unfold kapK16; norm_num
      nlinarith
    have hf0 : (0 : ℚ) ≤ certTblK3s16.f ((2 : Fin 40), ⟨12, by omega⟩) := by
      have : (1 : ℚ) ≤ certTblK3s16.f ((2 : Fin 40), ⟨12, by omega⟩) := by decide +kernel
      linarith
    have hk0 : (0 : ℚ) ≤ (141 / 50 : ℚ) * kapK16 ^ (10 + n) := by unfold kapK16; positivity
    have hd : fKd certTblK3s16 (12 + n) = certTblK3s16.f ((2 : Fin 40), ⟨12, by omega⟩) := fKd_of_le _ _ (by omega)
    rw [show 12 + (n + 1) = (12 + n) + 1 by omega, blockProdK3_succ, hd]
    calc blockProdK3 certTblK3s16 (12 + n) * certTblK3s16.f ((2 : Fin 40), ⟨12, by omega⟩)
        ≤ ((141 / 50 : ℚ) * kapK16 ^ (10 + n)) * kapK16 := mul_le_mul ih h12 hf0 hk0
      _ = (141 / 50 : ℚ) * kapK16 ^ (10 + (n + 1)) := by ring

/-- The K block product at s10: `<= M * kappa_s^(L-2)` for every block of `L >= 2` kid sites. -/
theorem blockProdK3_le10 (L : ℕ) (hL : 2 ≤ L) : blockProdK3 certTblK3s10 L ≤ (347 / 100 : ℚ) * kapK10 ^ (L - 2) := by
  by_cases h : L < 12
  · exact blockProdK3_small10 ⟨L, h⟩ hL
  · obtain ⟨n, rfl⟩ : ∃ n, L = 12 + n := ⟨L - 12, by omega⟩
    have := blockProdK3_ge10 n
    rwa [show 12 + n - 2 = 10 + n by omega]

/-- The same at s16. -/
theorem blockProdK3_le16 (L : ℕ) (hL : 2 ≤ L) : blockProdK3 certTblK3s16 L ≤ (141 / 50 : ℚ) * kapK16 ^ (L - 2) := by
  by_cases h : L < 12
  · exact blockProdK3_small16 ⟨L, h⟩ hL
  · obtain ⟨n, rfl⟩ : ∃ n, L = 12 + n := ⟨L - 12, by omega⟩
    have := blockProdK3_ge16 n
    rwa [show 12 + n - 2 = 10 + n by omega]

#print axioms blockProdK3_succ
#print axioms fKd_of_le
#print axioms fK_ratio_le10
#print axioms fK_ratio_le16
#print axioms fK_ratio_tail10
#print axioms fK_ratio_tail16
#print axioms blockProdK3_small10
#print axioms blockProdK3_small16
#print axioms blockProdK3_base10
#print axioms blockProdK3_base16
#print axioms blockProdK3_ge10
#print axioms blockProdK3_ge16
#print axioms blockProdK3_le10
#print axioms blockProdK3_le16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
