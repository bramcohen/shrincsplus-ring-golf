import Uniform2754HighSourceOrderedEventOrdPairBlockProd
/-!
Doubled stretch ratios against `Phi_s = 36 * kappa_s^(L-2)` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Corollaries of OrdDoubledBlockProd and OrdPairBlockProd (stacked on both): single doubled site `<= 192/1000` (s10), `154/1000` (s16)
of `36 * kappa_s^(L-2)`; doubled pair `<= 375/1000` (s10), `301/1000` (s16).  No Xi credit used.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dRatio10 (d L : ℕ) (hdL : d < L) (hL : 2 ≤ L) :
    dBlockProd certTblK4s10 d L ≤ (192 / 1000 : ℚ) * (36 * kapD10 ^ (L - 2)) := by
  have h := dBlockProd_le10 d L hdL hL
  have hk : (0 : ℚ) ≤ kapD10 ^ (L - 2) := pow_nonneg (by unfold kapD10; norm_num) _
  nlinarith

theorem pRatio10 (d L : ℕ) (hL : d + 3 ≤ L) :
    pairProd certTblK4s10 d L ≤ (376 / 1000 : ℚ) * (36 * kapD10 ^ (L - 2)) := by
  have h := pairProd_le10 d L hL
  have hk : (0 : ℚ) ≤ kapD10 ^ (L - 2) := pow_nonneg (by unfold kapD10; norm_num) _
  nlinarith

theorem dRatio16 (d L : ℕ) (hdL : d < L) (hL : 2 ≤ L) :
    dBlockProd certTblK4s16 d L ≤ (154 / 1000 : ℚ) * (36 * kapD16 ^ (L - 2)) := by
  have h := dBlockProd_le16 d L hdL hL
  have hk : (0 : ℚ) ≤ kapD16 ^ (L - 2) := pow_nonneg (by unfold kapD16; norm_num) _
  nlinarith

theorem pRatio16 (d L : ℕ) (hL : d + 3 ≤ L) :
    pairProd certTblK4s16 d L ≤ (301 / 1000 : ℚ) * (36 * kapD16 ^ (L - 2)) := by
  have h := pairProd_le16 d L hL
  have hk : (0 : ℚ) ≤ kapD16 ^ (L - 2) := pow_nonneg (by unfold kapD16; norm_num) _
  nlinarith

#print axioms dRatio10
#print axioms pRatio10
#print axioms dRatio16
#print axioms pRatio16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
