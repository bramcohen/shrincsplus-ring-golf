import Uniform2754HighSourceOrderedEventOrdCertTableK3
/-!
The background factors of the K3 table are negligible (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdCertTableK3 (integrated).  Check by `decide +kernel` and `pow_le_pow_right₀`.

`fB` is the `f` of the background column B (kind 0), `fBK` that of the background-left-of-kid column BK (kind 35).  Both are at least 1.
For `n <= 2049` (the number of sites of the chain) `fB ^ n <= 1.0000062` at both dates, `fBK ^ n <= 1.04` (s10), `1.0004` (s16), and so
`fB ^ n * fBK ^ k <= 1.05` (s10), `1.0005` (s16) for `n, k <= 2049`: the background and BK factors of `Pf` cost at most this on top of the K block products.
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

#print axioms fBg10_top
#print axioms fBKg10_top
#print axioms fBg16_top
#print axioms fBKg16_top
#print axioms bgProd10
#print axioms bgProd16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
