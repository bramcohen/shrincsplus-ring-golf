import Alias29Pooled

/-! UNTESTED. Positivity of the pooled bank on the late range: `0 < pooled k j` for `k < 3` and `8 <= j <= 28`, checked by kernel
evaluation of the stored literals, and `pooled_pos` for `i : Fin 3` and `8 <= q <= 28` (the positive denominator of the W7
late cuts). No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Load

theorem pooled_pos_all : ∀ k < 3, ∀ j < 29, 8 ≤ j → 0 < pooled k j := by
  decide +kernel

theorem pooled_pos (i : Fin 3) (q : ℕ) (h8 : 8 ≤ q) (h28 : q ≤ 28) : 0 < pooled i.val q :=
  pooled_pos_all i.val i.isLt q (by omega) h8

#print axioms pooled_pos_all
#print axioms pooled_pos
end Short2755.Primary.RootGame.Alias29.Load
