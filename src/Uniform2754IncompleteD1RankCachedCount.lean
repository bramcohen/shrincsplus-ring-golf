import Uniform2754IncompleteD1RankCached

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def cachedRankCount (b fail : ℕ) (masks : List ℕ) : ℤ :=
  let required := masks.foldl (· ||| ·) 0
  let subsets := (List.range 16).filter fun d =>
    (d &&& required) == d && (d &&& fail) == 0
  (subsets.map fun d =>
    let size := ((List.range 4).filter (fun i => d.testBit i)).length
    (-1 : ℤ)^size * cachedCost b (masks.map fun m => m &&& (d ||| fail))).sum

theorem cachedRankCountEq (b fail : ℕ) (masks : List ℕ) :
    cachedRankCount b fail masks = rankCount b fail masks := by
  rw [←fastRankEq]
  simp only [cachedRankCount,fastRankCount,cachedCostEq,maskCost,List.map_map]
  rfl

def cachedQuote (b fail : ℕ) (ms : List ℕ) :=
  if ms.isEmpty then unit else
  ceilDiv ((cachedRankCount b fail ms).toNat * unit) (wordCount b ^ (ms.length+1))

theorem cachedQuoteEq (t : ℕ) (last : Bool) (ms : List ℕ) :
    cachedQuote (t/4) (if last then 2^(t%4) else 0) ms = rankPrice t last ms := by
  simp only [cachedQuote,rankPrice,cachedRankCountEq]

def quoteKey (b key : ℕ) := cachedQuote b (key%16) (decodeMasks 7 (key/16))

#print axioms cachedQuoteEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
