import Uniform2754RimArithmeticDefCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
def rawWords : List Word :=
 (List.range 8).flatMap fun i =>
  (List.range 8).flatMap fun j =>
   (List.range 8).filterMap fun k =>
    if 5 ≤ i+j+k ∧ i+j+k ≤ 12 then some [i,j,k,12-(i+j+k)] else none
def weight (i : ℕ) := (i+1)*2025/315 - i*2025/315
def words : List (Word × ℕ) := rawWords.zipIdx.map fun z => (z.1,weight z.2)
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
