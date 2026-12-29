import RetainFastScore2752
import Uniform2754ChainWarmProofTraceCube16B1
import Uniform2754ChainWarmProofTraceCube16B7

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000
def s6 : Config := ⟨16,6,1,883860568329288787424308,WarmCore.Cube16B1.data,WarmCore.Cube16B7.data⟩
def y6 := youngList 16 1 6 (mass s6 0)
def c6 := expand (freshColumns 6) y6
def b6 := (radix (fun x => rowIndex x.1) 26 c6).foldr RetainBatch2752.attach []
theorem sizes6 : y6.length = 27 ∧ c6.length = 182 ∧ b6.length = 77 ∧
    value (fun _ => 1) c6 =
      541105141469824448842434498893183979235513474480020810938888279 := by
  decide +kernel
end RetainPacked2752.Check6
namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
def oneRow := emitVec 16 1 6 ⟨1,0,0,0,0,1,false,false⟩ (fun _ => 76157484904558751262099501079541586367366467991688344400)
theorem oneRowTest : value (fun _ => 1) oneRow = 658110125912692274518011974734851053527172912434819218220030229344332048992356416212745741926400000000000 := by
  decide +kernel
end RetainPacked2752.Check6
