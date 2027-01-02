import ShrinkSmallSeries2752
namespace Uniform2754.Small.Packed.Series.Q1
open FastList
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000
private def ws : List Nat := eval% buildSmallWords 1 (0x9223b546d869fb8d1eb041d364f68819ab3cce5ff18314a637c95aec7e1 <<< 256)
def val : ℕ → ℕ → ℕ := valOfList ws
def v := lookup val
theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) :
    test low 1 v u b = true := verifiedOf 1 val hu hb
end Uniform2754.Small.Packed.Series.Q1
