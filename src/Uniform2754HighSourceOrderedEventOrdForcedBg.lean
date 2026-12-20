import Uniform2754HighSourceOrderedEventOrdCutForced
/-!
Forced terms at background window sites, and the form (b) combination (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Stacked on OrdCutForced (afe166152, fixed version).
`forced_bg_le` : under exactly the hypotheses of `cutB_occ_le_cert_small`, if the cut site activity is at most `bg`
(a BACKGROUND window site), then `act (c - 1) * O2B u act c <= bg * (th 0 * (Pf f 2048 0 * f 2048))`.
`formB_le_of_forced` : `Zno + Xi * (F1 + F2 + F3 + F4) <= C + 4 * Xi * (bg * T)` when `Zno <= C` and each `F_k <= bg * T`.
`formB_le_one_add` : if moreover `4 * Xi * (bg * T) <= eps * C`, then `<= (1 + eps) * C`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem forced_bg_le {u : ℚ} {act : ZMod 2049 → ℚ} {f th : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049)
    (hf : ∀ j, j ≤ 2049 → 1 ≤ f j) (hth : ∀ j, j ≤ 2050 → 1 ≤ th j)
    (hO : ∀ j : ℕ, j ≤ 2048 → 1 + (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0) * th (j + 1) ≤
      th j * f j)
    (hE : ∀ j : ℕ, j ≤ 2048 → f (j + 1) + u * (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0) *
      (if j + 1 < 2048 then act (c + ((j + 1 : ℕ) : ZMod 2049)) else if j + 1 = 2048 then 1 else 0) * th (j + 2) ≤
      f j * f (j + 1))
    (bg : ℚ) (hbg : act (c - 1) ≤ bg) :
    act (c - 1) * O2B u act c ≤ bg * (th 0 * (Pf f 2048 0 * f 2048)) := by
  have h := cutB_occ_le_cert_small hu hu1 hact c hf hth hO hE
  have hP : 0 ≤ Pf f 2048 0 := by
    rw [Pf_eq_prod]
    exact Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hf _ (by have := Finset.mem_range.1 hj; omega)))
  have hT : 0 ≤ th 0 * (Pf f 2048 0 * f 2048) :=
    mul_nonneg (le_trans zero_le_one (hth 0 (by omega))) (mul_nonneg hP (le_trans zero_le_one (hf 2048 (by omega))))
  calc act (c - 1) * O2B u act c ≤ act (c - 1) * th 0 * (Pf f 2048 0 * f 2048) := h
    _ = act (c - 1) * (th 0 * (Pf f 2048 0 * f 2048)) := by ring
    _ ≤ bg * (th 0 * (Pf f 2048 0 * f 2048)) := mul_le_mul_of_nonneg_right hbg hT

theorem formB_le_of_forced (Zno C Xi bg T F1 F2 F3 F4 : ℚ) (hXi : 0 ≤ Xi) (hZ : Zno ≤ C)
    (h1 : F1 ≤ bg * T) (h2 : F2 ≤ bg * T) (h3 : F3 ≤ bg * T) (h4 : F4 ≤ bg * T) :
    Zno + Xi * (F1 + F2 + F3 + F4) ≤ C + 4 * Xi * (bg * T) := by
  have h : F1 + F2 + F3 + F4 ≤ 4 * (bg * T) := by linarith
  have := mul_le_mul_of_nonneg_left h hXi
  linarith

theorem formB_le_one_add (Zno C Xi bg T F1 F2 F3 F4 eps : ℚ) (hXi : 0 ≤ Xi) (hZ : Zno ≤ C)
    (h1 : F1 ≤ bg * T) (h2 : F2 ≤ bg * T) (h3 : F3 ≤ bg * T) (h4 : F4 ≤ bg * T)
    (he : 4 * Xi * (bg * T) ≤ eps * C) :
    Zno + Xi * (F1 + F2 + F3 + F4) ≤ (1 + eps) * C := by
  have := formB_le_of_forced Zno C Xi bg T F1 F2 F3 F4 hXi hZ h1 h2 h3 h4
  linarith

#print axioms forced_bg_le
#print axioms formB_le_of_forced
#print axioms formB_le_one_add

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
