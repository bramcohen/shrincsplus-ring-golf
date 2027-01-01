import ShrinkSmallSeries2752
namespace Uniform2754.Small.Packed.Series.Q3
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000
private def t16_11 : Nat := 0x32f0c87be4dd3ee3a55de71ad2e93797e3f5a6d14ef9ab3d8a6bbb530cc250001308767cba17ffdb13113f05cf040e57484ac829d93fc6d7dc3d64bbab9e000000a8e97ee5665947f9ab590b728b4dc560389254c6ddc6e9036885a59aead00000001605f23f591b3e3b22de862c1c5f551b25179628b4a4dc85521fdac53
private def t16_10 : Nat := eval% deriveWord 3 16 10 t16_11
private def t16_9 : Nat := eval% deriveWord 3 16 9 t16_10
private def t16_8 : Nat := eval% deriveWord 3 16 8 t16_9
private def t16_7 : Nat := eval% deriveWord 3 16 7 t16_8
private def t16_6 : Nat := eval% deriveWord 3 16 6 t16_7
private def t16_5 : Nat := eval% deriveWord 3 16 5 t16_6
private def t16_4 : Nat := eval% deriveWord 3 16 4 t16_5
private def t32_4 : Nat := eval% deriveWord 3 32 4 t16_5
private def t64_4 : Nat := eval% deriveWord 3 64 4 t16_5
private def t16_3 : Nat := eval% deriveWord 3 16 3 t16_4
private def t32_3 : Nat := eval% deriveWord 3 32 3 t32_4
private def t64_3 : Nat := eval% deriveWord 3 64 3 t64_4
private def t16_2 : Nat := eval% deriveWord 3 16 2 t16_3
private def t32_2 : Nat := eval% deriveWord 3 32 2 t32_3
private def t64_2 : Nat := eval% deriveWord 3 64 2 t64_3
private def t16_1 : Nat := eval% deriveWord 3 16 1 t16_2
private def t32_1 : Nat := eval% deriveWord 3 32 1 t32_2
private def t64_1 : Nat := eval% deriveWord 3 64 1 t64_2
private def t16_0 : Nat := eval% deriveWord 3 16 0 t16_1
private def t32_0 : Nat := eval% deriveWord 3 32 0 t32_1
private def t64_0 : Nat := eval% deriveWord 3 64 0 t64_1
def val : ℕ → ℕ → ℕ
 | 16, 0 => t16_0
 | 16, 1 => t16_1
 | 16, 2 => t16_2
 | 16, 3 => t16_3
 | 16, 4 => t16_4
 | 16, 5 => t16_5
 | 16, 6 => t16_6
 | 16, 7 => t16_7
 | 16, 8 => t16_8
 | 16, 9 => t16_9
 | 16, 10 => t16_10
 | 16, 11 => t16_11
 | 32, 0 => t32_0
 | 32, 1 => t32_1
 | 32, 2 => t32_2
 | 32, 3 => t32_3
 | 32, 4 => t32_4
 | 64, 0 => t64_0
 | 64, 1 => t64_1
 | 64, 2 => t64_2
 | 64, 3 => t64_3
 | 64, 4 => t64_4
 | _, _ => 0
def v := lookup val
theorem pass0 : checks 3 v 16 0 5 = true := by decide +kernel
theorem pass1 : checks 3 v 32 0 5 = true := by decide +kernel
theorem pass2 : checks 3 v 64 0 5 = true := by decide +kernel
theorem pass3 : checks 3 v 16 5 6 = true := by decide +kernel
theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) :
    test low 3 v u b = true := Series.split (z:=val) hu hb pass0 pass1 pass2 pass3
#print axioms pass0
#print axioms pass1
#print axioms pass2
#print axioms pass3
#print axioms verified
end Uniform2754.Small.Packed.Series.Q3
