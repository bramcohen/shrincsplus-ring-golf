import Uniform2754HighSourceOrderedEventOrdSliceAssembly
import Uniform2754HighSourceOrderedEventOrdForcedLine
/-!
The upper side of form (b), assembled against Dan's definitions.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdSliceAssembly (`cutB`, `O2B`, `zeroAt`, `forcedB`, `formB`) and OrdForcedLine (`forced_line_le`), both integrated.
* `forcedB_le_cert` : `forcedB u act cs ck <= bg * (th 0 * (Pf f 2048 0 * f 2048))` under the certificate hypotheses of the forced line
  (the cut line `c = ck + 1` of the activity `zeroAt act cs`) and `zeroAt act cs ck <= bg` (a background window site): one application of `forced_line_le`
  with `act' := zeroAt act cs`.
* `formB_le_real` : with `cutB <= C`, the four forced terms `<= bg * T` and `4 * (Xi - 1) * (bg * T) <= eps * C`:
  `formB u Xi act c1 c2 c3 c4 c <= (1 + eps) * C` (real numbers, `1 <= Xi`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem forcedB_le_cert {u : ℚ} {act : ZMod 2049 → ℚ} {f th : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hact : ∀ v, 0 ≤ act v) (cs : List (ZMod 2049)) (ck : ZMod 2049)
    (hf : ∀ j, j ≤ 2049 → 1 ≤ f j) (hth : ∀ j, j ≤ 2050 → 1 ≤ th j)
    (hO : ∀ j : ℕ, j ≤ 2048 → 1 + (if j < 2048 then zeroAt act cs (ck + 1 + (j : ZMod 2049)) else if j = 2048 then 1 else 0) *
      th (j + 1) ≤ th j * f j)
    (hE : ∀ j : ℕ, j ≤ 2048 → f (j + 1) + u * (if j < 2048 then zeroAt act cs (ck + 1 + (j : ZMod 2049)) else if j = 2048 then 1 else 0) *
      (if j + 1 < 2048 then zeroAt act cs (ck + 1 + ((j + 1 : ℕ) : ZMod 2049)) else if j + 1 = 2048 then 1 else 0) * th (j + 2) ≤
      f j * f (j + 1))
    (bg : ℚ) (hbg : zeroAt act cs ck ≤ bg) :
    forcedB u act cs ck ≤ bg * (th 0 * (Pf f 2048 0 * f 2048)) := by
  unfold forcedB
  exact forced_line_le hu hu1 (zeroAt_nonneg hact cs) ck hf hth hO hE bg hbg

theorem formB_le_real (u : ℚ) (Xi : ℝ) (hXi : 1 ≤ Xi) (act : ZMod 2049 → ℚ) (c1 c2 c3 c4 c : ZMod 2049)
    (C bg T eps : ℝ) (hC : ((cutB u act c : ℚ) : ℝ) ≤ C)
    (h1 : ((forcedB u act [] c1 : ℚ) : ℝ) ≤ bg * T) (h2 : ((forcedB u act [c1] c2 : ℚ) : ℝ) ≤ bg * T)
    (h3 : ((forcedB u act [c1, c2] c3 : ℚ) : ℝ) ≤ bg * T) (h4 : ((forcedB u act [c1, c2, c3] c4 : ℚ) : ℝ) ≤ bg * T)
    (he : 4 * (Xi - 1) * (bg * T) ≤ eps * C) :
    formB u Xi act c1 c2 c3 c4 c ≤ (1 + eps) * C := by
  unfold formB
  have hs : ((forcedB u act [] c1 : ℚ) : ℝ) + ((forcedB u act [c1] c2 : ℚ) : ℝ) +
      ((forcedB u act [c1, c2] c3 : ℚ) : ℝ) + ((forcedB u act [c1, c2, c3] c4 : ℚ) : ℝ) ≤ 4 * (bg * T) := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hs (sub_nonneg.2 hXi)
  nlinarith [hm, he, hC]

#print axioms forcedB_le_cert
#print axioms formB_le_real

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
