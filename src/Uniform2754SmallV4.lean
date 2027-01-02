import ShrinkSmallSeries2752
namespace Uniform2754.Small.Packed.Series.Q4
open FastList
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000
private def ws : List Nat := eval% buildSmallWords 4 0x1000000000000000000000000000000000000000000000000000000000000000032fa48de70bb4dec8f62c751cb30b3b9dceae604b18b65466a406cc75c6c7000131237d02973bade8620e5d3b10c3b5c54d249f8e3d767f19847b3567417200000af86e35f3cca977f7b75610961259e636abba68915c06deaf446f1c03bc00000002f170471973e0d0c53bef13d305aab3f8ba4f16b5752ffcb2c97a9e46
def val : ℕ → ℕ → ℕ := valOfList ws
def v := lookup val
theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) :
    test low 4 v u b = true := verifiedOf 4 val hu hb
end Uniform2754.Small.Packed.Series.Q4
