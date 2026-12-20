import Uniform2754HighSourceOrderedEventOrdWordSupport
import Uniform2754HighSourceOrderedEventOrdWordBearing

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
noncomputable section
local notation "Z" => Forest.Off
variable (w : ℕ → Bool) {u : Data} {p : Forest.FPar} (hrate : Rates u p) (ok : Valid u)

include hrate ok in
theorem early {t : ℕ} (ht : 1 ≤ t) (hu : t ≤ 7) (x : Z) :
    0 ≤ total w p t x ∧ total w p t x ≤ 1 := by
  induction t generalizing x with
  | zero => omega
  | succ s ih =>
    by_cases hs : s = 0
    · subst s
      simp [total,Forest.depth]
    have hs' : 1 ≤ s := by omega
    have he := e_bounds_through w hrate ok (t:=s+1) (by omega) (by omega) x
    rw [if_pos (show s+1 < 8 by omega)] at he
    have H (y : Z) : 0 ≤ augmented w p s y ∧ augmented w p s y ≤ 1 := by
      by_cases hy : y = Forest.eps w s
      · subst y
        simp [augmented,root_empty w p hs']
      simpa [augmented,hy] using ih hs' (by omega) y
    have hz : 0 ≤ augmented w p s (Forest.par0 w (s+1) x) + augmented w p s (Forest.par1 w (s+1) x) ∧
        augmented w p s (Forest.par0 w (s+1) x) + augmented w p s (Forest.par1 w (s+1) x) ≤ 1 := by
      by_cases h0 : Reach w s (Forest.par0 w (s+1) x)
      · have h1 : ¬ Reach w s (Forest.par1 w (s+1) x) := fun h =>
          exclusive w (t:=s+1) (by omega) x ⟨h0,h⟩
        rw [unreachable w p hs' h1,add_zero]
        exact H _
      rw [unreachable w p hs' h0,zero_add]
      exact H _
    rw [total_step w p hs']
    exact ⟨mul_nonneg he.1 hz.1,mul_le_one₀ he.2 hz.1 hz.2⟩

include hrate ok in
theorem seed_bound (x : Z) :
    0 ≤ total w p 7 x ∧ total w p 7 x ≤ scaled (u.mass 7 (w 5) (w 6) (w 7) x.val) := by
  have h := early w hrate ok (t:=7) (by decide) (by decide) x
  refine ⟨h.1,?_⟩
  by_cases hx : total w p 7 x = 0
  · rw [hx]
    exact sc0 _
  have h0 : x ≠ 0 := by
    rintro rfl
    exact hx (path_empty w p (by decide) (by decide))
  have hr : x ≠ Forest.eps w 7 := by
    rintro rfl
    exact hx (root_empty w p (by decide))
  have hi := ok.initial (w 5) (w 6) (w 7) (ZMod.val_lt x)
  rw [seed_eq w (total_reach w p (by decide) x hx) h0 hr] at hi
  apply h.2.trans
  rw [scaled,le_div_iff₀ dpos,one_mul]
  exact_mod_cast hi

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
