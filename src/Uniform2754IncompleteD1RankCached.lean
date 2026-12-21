import Uniform2754IncompleteD1RankCacheData0
import Uniform2754IncompleteD1RankCacheData1
import Uniform2754IncompleteD1RankCacheData2

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def cachedKey (b key : ℕ) :=
  if b = 0 then cacheValue0 key else if b = 1 then cacheValue1 key else cacheValue2 key

theorem cachedKeyEq {b : ℕ} (hb : b ≤ 2) (key : ℕ) : cachedKey b key = evalKey b key := by
  rw [cachedKey]
  split
  · rename_i h
    rw [cacheValueEq0,h]
  split
  · rename_i h
    rw [cacheValueEq1,h]
  rw [cacheValueEq2,show b = 2 by omega]

def cachedProduct (b : ℕ) (ms : List ℕ) :=
  let key := encodeMasks ms
  if decodeMasks 8 key = ms then cachedKey b key else runTotal b ms

theorem cachedProductEq {b : ℕ} (hb : b ≤ 2) (ms : List ℕ) :
    cachedProduct b ms = runTotal b ms := by
  unfold cachedProduct
  dsimp only
  split
  · rename_i h
    rw [cachedKeyEq hb,evalKey,h]
  rfl

def cachedCost (b : ℕ) (ms : List ℕ) :=
  if b ≤ 2 ∧ ms.all (· < 16) then
    wordCount b ^ ms.count 0 * cachedProduct b (trimmed ms)
  else maskCost b ms

theorem cachedCostEq (b : ℕ) (ms : List ℕ) :
    cachedCost b ms = maskCost b ms := by
  rw [←packedCostEq,cachedCost,packedCost]
  split
  · rename_i h
    rw [cachedProductEq h.1,runTotalEq h.1]
  rfl

#print axioms cachedCostEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
