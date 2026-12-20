import Uniform2754HighSourceOrderedEventOrdCertTableK3
import Uniform2754HighSourceOrderedEventOrdKBlockProd
/-!
The background factors of the K3 table are negligible (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdCertTableK3 (integrated).  Check by `decide +kernel` and `pow_le_pow_right₀`.

`fB` is the `f` of the background column B (kind 0), `fBK` that of the background-left-of-kid column BK (kind 35).  Both are at least 1.
For `n <= 2049` (the number of sites of the chain) `fB ^ n <= 1.0000062` at both dates, `fBK ^ n <= 1.04` (s10), `1.0004` (s16), and so
`fB ^ n * fBK ^ k <= 1.05` (s10), `1.0005` (s16) for `n, k <= 2049`: the background and BK factors of `Pf` cost at most this on top of the K block products.
The line form of `OrdLineBlocksK3`: `fB ^ 2047 * fBp * prod over blocks L of (fBK * blockProdK3 L) <= 1.05 * prod over blocks of blockProdK3 L` (`pfBg10`, s16: `1.0005`),
for a block list of length at most 2049.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

def fBg10 : ℚ := certTblK3s10.f ((0 : Fin 40), (0 : Fin 13))
def fBKg10 : ℚ := certTblK3s10.f ((35 : Fin 40), (0 : Fin 13))
def fBg16 : ℚ := certTblK3s16.f ((0 : Fin 40), (0 : Fin 13))
def fBKg16 : ℚ := certTblK3s16.f ((35 : Fin 40), (0 : Fin 13))

theorem fBg10_ge : 1 ≤ fBg10 := by unfold fBg10; decide +kernel
theorem fBKg10_ge : 1 ≤ fBKg10 := by unfold fBKg10; decide +kernel
theorem fBg16_ge : 1 ≤ fBg16 := by unfold fBg16; decide +kernel
theorem fBKg16_ge : 1 ≤ fBKg16 := by unfold fBKg16; decide +kernel

theorem fBg10_top : fBg10 ^ 2049 ≤ (10000062 / 10000000 : ℚ) := by unfold fBg10; decide +kernel
theorem fBKg10_top : fBKg10 ^ 2049 ≤ (104 / 100 : ℚ) := by unfold fBKg10; decide +kernel
theorem fBg16_top : fBg16 ^ 2049 ≤ (10000062 / 10000000 : ℚ) := by unfold fBg16; decide +kernel
theorem fBKg16_top : fBKg16 ^ 2049 ≤ (10004 / 10000 : ℚ) := by unfold fBKg16; decide +kernel

theorem fBg10_pow (n : ℕ) (hn : n ≤ 2049) : fBg10 ^ n ≤ 10000062 / 10000000 :=
  (pow_le_pow_right₀ fBg10_ge hn).trans fBg10_top
theorem fBKg10_pow (n : ℕ) (hn : n ≤ 2049) : fBKg10 ^ n ≤ 104 / 100 :=
  (pow_le_pow_right₀ fBKg10_ge hn).trans fBKg10_top
theorem fBg16_pow (n : ℕ) (hn : n ≤ 2049) : fBg16 ^ n ≤ 10000062 / 10000000 :=
  (pow_le_pow_right₀ fBg16_ge hn).trans fBg16_top
theorem fBKg16_pow (n : ℕ) (hn : n ≤ 2049) : fBKg16 ^ n ≤ 10004 / 10000 :=
  (pow_le_pow_right₀ fBKg16_ge hn).trans fBKg16_top

/-- The background and BK factors together at s10. -/
theorem bgProd10 (n k : ℕ) (hn : n ≤ 2049) (hk : k ≤ 2049) : fBg10 ^ n * fBKg10 ^ k ≤ 105 / 100 := by
  have h1 := fBg10_pow n hn
  have h2 := fBKg10_pow k hk
  have h3 : (0 : ℚ) ≤ fBKg10 ^ k := pow_nonneg (le_trans zero_le_one fBKg10_ge) k
  calc fBg10 ^ n * fBKg10 ^ k ≤ (10000062 / 10000000) * (104 / 100) := mul_le_mul h1 h2 h3 (by norm_num)
    _ ≤ 105 / 100 := by norm_num

/-- The background and BK factors together at s16. -/
theorem bgProd16 (n k : ℕ) (hn : n ≤ 2049) (hk : k ≤ 2049) : fBg16 ^ n * fBKg16 ^ k ≤ 10005 / 10000 := by
  have h1 := fBg16_pow n hn
  have h2 := fBKg16_pow k hk
  have h3 : (0 : ℚ) ≤ fBKg16 ^ k := pow_nonneg (le_trans zero_le_one fBKg16_ge) k
  calc fBg16 ^ n * fBKg16 ^ k ≤ (10000062 / 10000000) * (10004 / 10000) := mul_le_mul h1 h2 h3 (by norm_num)
    _ ≤ 10005 / 10000 := by norm_num


theorem prod_map_const_mul (c : ℚ) (g : ℕ → ℚ) (l : List ℕ) :
    (l.map (fun L => c * g L)).prod = c ^ l.length * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
    ring

theorem blockProdK3_one_le (tb : CertTable TyK3) (h : ∀ e : Fin 13, 1 ≤ tb.f ((2 : Fin 40), e)) (L : ℕ) :
    1 ≤ blockProdK3 tb L := by
  induction L with
  | zero => simp [blockProdK3]
  | succ n ih =>
    rw [blockProdK3_succ]
    exact one_le_mul_of_one_le_of_one_le ih (h _)

theorem list_blockProd_nonneg (tb : CertTable TyK3) (h : ∀ e : Fin 13, 1 ≤ tb.f ((2 : Fin 40), e)) (l : List ℕ) :
    0 ≤ (l.map (blockProdK3 tb)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (le_trans zero_le_one (blockProdK3_one_le tb h a)) ih

def fBpg10 : ℚ := certTblK3s10.f ((38 : Fin 40), (0 : Fin 13))
theorem fBpg10_ge : 1 ≤ fBpg10 := by unfold fBpg10; decide +kernel
theorem fBpg10_le : fBpg10 ≤ (1000002 / 1000000 : ℚ) := by unfold fBpg10; decide +kernel
theorem fK_ge_one10 : ∀ e : Fin 13, 1 ≤ certTblK3s10.f ((2 : Fin 40), e) := by decide +kernel

/-- The line form at date 10: `f_B ^ 2047 * f_Bp * prod over blocks (f_BK * blockProdK3 L) <= 105 / 100 * prod over blocks blockProdK3 L`. -/
theorem pfBg10 (l : List ℕ) (hlen : l.length ≤ 2049) :
    fBg10 ^ 2047 * fBpg10 * (l.map (fun L => fBKg10 * blockProdK3 certTblK3s10 L)).prod ≤
      (105 / 100 : ℚ) * (l.map (blockProdK3 certTblK3s10)).prod := by
  rw [prod_map_const_mul]
  have hG := list_blockProd_nonneg certTblK3s10 fK_ge_one10 l
  have h1 := fBg10_pow 2047 (by norm_num)
  have h2 := fBKg10_pow l.length hlen
  have h3 := fBpg10_le
  have hBp0 : (0 : ℚ) ≤ fBpg10 := le_trans zero_le_one fBpg10_ge
  have hAB : fBg10 ^ 2047 * fBpg10 ≤ (10000062 / 10000000 : ℚ) * (1000002 / 1000000 : ℚ) := mul_le_mul h1 h3 hBp0 (by norm_num)
  have hCG : fBKg10 ^ l.length * (l.map (blockProdK3 certTblK3s10)).prod ≤ (104 / 100 : ℚ) * (l.map (blockProdK3 certTblK3s10)).prod :=
    mul_le_mul_of_nonneg_right h2 hG
  calc fBg10 ^ 2047 * fBpg10 * (fBKg10 ^ l.length * (l.map (blockProdK3 certTblK3s10)).prod)
      ≤ ((10000062 / 10000000 : ℚ) * (1000002 / 1000000 : ℚ)) * ((104 / 100 : ℚ) * (l.map (blockProdK3 certTblK3s10)).prod) :=
        mul_le_mul hAB hCG (mul_nonneg (pow_nonneg (le_trans zero_le_one fBKg10_ge) _) hG) (by norm_num)
    _ = ((10000062 / 10000000 : ℚ) * (1000002 / 1000000 : ℚ) * 104 / 100) * (l.map (blockProdK3 certTblK3s10)).prod := by ring
    _ ≤ (105 / 100 : ℚ) * (l.map (blockProdK3 certTblK3s10)).prod := mul_le_mul_of_nonneg_right (by norm_num) hG

def fBpg16 : ℚ := certTblK3s16.f ((38 : Fin 40), (0 : Fin 13))
theorem fBpg16_ge : 1 ≤ fBpg16 := by unfold fBpg16; decide +kernel
theorem fBpg16_le : fBpg16 ≤ (1000001 / 1000000 : ℚ) := by unfold fBpg16; decide +kernel
theorem fK_ge_one16 : ∀ e : Fin 13, 1 ≤ certTblK3s16.f ((2 : Fin 40), e) := by decide +kernel

/-- The line form at date 16: `f_B ^ 2047 * f_Bp * prod over blocks (f_BK * blockProdK3 L) <= 10005 / 10000 * prod over blocks blockProdK3 L`. -/
theorem pfBg16 (l : List ℕ) (hlen : l.length ≤ 2049) :
    fBg16 ^ 2047 * fBpg16 * (l.map (fun L => fBKg16 * blockProdK3 certTblK3s16 L)).prod ≤
      (10005 / 10000 : ℚ) * (l.map (blockProdK3 certTblK3s16)).prod := by
  rw [prod_map_const_mul]
  have hG := list_blockProd_nonneg certTblK3s16 fK_ge_one16 l
  have h1 := fBg16_pow 2047 (by norm_num)
  have h2 := fBKg16_pow l.length hlen
  have h3 := fBpg16_le
  have hBp0 : (0 : ℚ) ≤ fBpg16 := le_trans zero_le_one fBpg16_ge
  have hAB : fBg16 ^ 2047 * fBpg16 ≤ (10000062 / 10000000 : ℚ) * (1000001 / 1000000 : ℚ) := mul_le_mul h1 h3 hBp0 (by norm_num)
  have hCG : fBKg16 ^ l.length * (l.map (blockProdK3 certTblK3s16)).prod ≤ (10004 / 10000 : ℚ) * (l.map (blockProdK3 certTblK3s16)).prod :=
    mul_le_mul_of_nonneg_right h2 hG
  calc fBg16 ^ 2047 * fBpg16 * (fBKg16 ^ l.length * (l.map (blockProdK3 certTblK3s16)).prod)
      ≤ ((10000062 / 10000000 : ℚ) * (1000001 / 1000000 : ℚ)) * ((10004 / 10000 : ℚ) * (l.map (blockProdK3 certTblK3s16)).prod) :=
        mul_le_mul hAB hCG (mul_nonneg (pow_nonneg (le_trans zero_le_one fBKg16_ge) _) hG) (by norm_num)
    _ = ((10000062 / 10000000 : ℚ) * (1000001 / 1000000 : ℚ) * 10004 / 10000) * (l.map (blockProdK3 certTblK3s16)).prod := by ring
    _ ≤ (10005 / 10000 : ℚ) * (l.map (blockProdK3 certTblK3s16)).prod := mul_le_mul_of_nonneg_right (by norm_num) hG

#print axioms fBg10_top
#print axioms fBKg10_top
#print axioms fBg16_top
#print axioms fBKg16_top
#print axioms bgProd10
#print axioms bgProd16
#print axioms prod_map_const_mul
#print axioms blockProdK3_one_le
#print axioms list_blockProd_nonneg
#print axioms pfBg10
#print axioms pfBg16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
