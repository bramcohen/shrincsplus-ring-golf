import Uniform2754HighSourceOrderedEventOrdForcedBg
/-!
The forced line of the form (b) decomposition, in the shape of `forcedB` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Stacked on OrdForcedBg.  Dan's `forcedB u act cs c := zeroAt act cs c * O2B u (zeroAt act cs) (c + 1)` is `act' c * O2B u act' (c + 1)` with
`act' := zeroAt act cs`.  `forced_line_le` : for any activity `act'` (the zeroed one) and the window site `ck`, under the certificate hypotheses of the
cut line `c := ck + 1` (sites `ck + 1 + j`, virtual site `j = 2048` of activity 1), if `act' ck <= bg` then
`act' ck * O2B u act' (ck + 1) <= bg * (th 0 * (Pf f 2048 0 * f 2048))`.
`forced_sum_le` : the four forced lines together, `(Xi - 1) * (F1 + F2 + F3 + F4) <= 4 * (Xi - 1) * (bg * T)`-form: with `cutBv <= C`,
`cutBv + (Xi - 1) * (F1 + F2 + F3 + F4) <= (1 + eps) * C` when `4 * (Xi - 1) * (bg * T) <= eps * C` (Xi >= 1).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem forced_line_le {u : ℚ} {act' : ZMod 2049 → ℚ} {f th : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hact : ∀ v, 0 ≤ act' v) (ck : ZMod 2049)
    (hf : ∀ j, j ≤ 2049 → 1 ≤ f j) (hth : ∀ j, j ≤ 2050 → 1 ≤ th j)
    (hO : ∀ j : ℕ, j ≤ 2048 → 1 + (if j < 2048 then act' (ck + 1 + (j : ZMod 2049)) else if j = 2048 then 1 else 0) * th (j + 1) ≤
      th j * f j)
    (hE : ∀ j : ℕ, j ≤ 2048 → f (j + 1) + u * (if j < 2048 then act' (ck + 1 + (j : ZMod 2049)) else if j = 2048 then 1 else 0) *
      (if j + 1 < 2048 then act' (ck + 1 + ((j + 1 : ℕ) : ZMod 2049)) else if j + 1 = 2048 then 1 else 0) * th (j + 2) ≤
      f j * f (j + 1))
    (bg : ℚ) (hbg : act' ck ≤ bg) :
    act' ck * O2B u act' (ck + 1) ≤ bg * (th 0 * (Pf f 2048 0 * f 2048)) := by
  have h := forced_bg_le (c := ck + 1) hu hu1 hact hf hth hO hE bg (by rw [add_sub_cancel_right]; exact hbg)
  rwa [add_sub_cancel_right] at h

theorem forced_sum_le (cutBv C Xi bg T F1 F2 F3 F4 eps : ℚ) (hXi : 1 ≤ Xi) (hc : cutBv ≤ C)
    (h1 : F1 ≤ bg * T) (h2 : F2 ≤ bg * T) (h3 : F3 ≤ bg * T) (h4 : F4 ≤ bg * T)
    (he : 4 * (Xi - 1) * (bg * T) ≤ eps * C) :
    cutBv + (Xi - 1) * (F1 + F2 + F3 + F4) ≤ (1 + eps) * C :=
  formB_le_one_add cutBv C (Xi - 1) bg T F1 F2 F3 F4 eps (by linarith) hc h1 h2 h3 h4 he

#print axioms forced_line_le
#print axioms forced_sum_le

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
