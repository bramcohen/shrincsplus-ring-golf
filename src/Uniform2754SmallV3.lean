import ShrinkSmallSeries2752
namespace Uniform2754.Small.Packed.Series.Q3
open FastList
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000
private def ws : List Nat := eval% buildSmallWords 3 0x32f0c87be4dd3ee3a55de71ad2e93797e3f5a6d14ef9ab3d8a6bbb530cc250001308767cba17ffdb13113f05cf040e57484ac829d93fc6d7dc3d64bbab9e000000a8e97ee5665947f9ab590b728b4dc560389254c6ddc6e9036885a59aead00000001605f23f591b3e3b22de862c1c5f551b25179628b4a4dc85521fdac53
def val : ℕ → ℕ → ℕ := valOfList ws
def v := lookup val
theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) :
    test low 3 v u b = true := verifiedOf 3 val hu hb
end Uniform2754.Small.Packed.Series.Q3
