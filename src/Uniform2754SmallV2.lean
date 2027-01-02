import ShrinkSmallSeries2752
namespace Uniform2754.Small.Packed.Series.Q2
open FastList
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000
private def ws : List Nat := eval% buildSmallWords 2 0x12feb597a4dd40cf896e7eba20b26f576aa912a7675268aa16ae715f78bd3000009f49a0d14068858e490d7f5e160cbc60f1337f78df1e9cd40017e1b53630000000074449f5796db48d169637163a598132d01070752dca84dffc5e55960
def val : ℕ → ℕ → ℕ := valOfList ws
def v := lookup val
theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) :
    test low 2 v u b = true := verifiedOf 2 val hu hb
end Uniform2754.Small.Packed.Series.Q2
