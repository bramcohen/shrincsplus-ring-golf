import Uniform2754LightPooledFixed
import Alias29Pooled

/-! UNTESTED. Bridge from the Init-only lookup `pooledFixed` to the bank `Load.pooled`: `pooled_fixed_all`
checks the 87 stored entries by kernel evaluation, `pooled_fixed` is the pointwise form for `k < 3` and
`j ≤ 28`, and `pooled_fixed_fin` the form used by the numeric bill, `pooled i.val q` for `i : Fin 3` and
`q ≤ 28`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Load

theorem pooled_fixed_all :
    ∀ k < 3, ∀ j < 29, pooled k j = Uniform2754.LightPooledFixed.pooledFixed k j := by
  decide +kernel

theorem pooled_fixed (k j : ℕ) (hk : k < 3) (hj : j ≤ 28) :
    pooled k j = Uniform2754.LightPooledFixed.pooledFixed k j :=
  pooled_fixed_all k hk j (by omega)

theorem pooled_fixed_fin (i : Fin 3) (q : ℕ) (hq : q ≤ 28) :
    pooled i.val q = Uniform2754.LightPooledFixed.pooledFixed i.val q :=
  pooled_fixed i.val q i.isLt hq

#print axioms pooled_fixed_all
#print axioms pooled_fixed
#print axioms pooled_fixed_fin
end Short2755.Primary.RootGame.Alias29.Load
