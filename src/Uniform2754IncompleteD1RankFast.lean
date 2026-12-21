import Uniform2754IncompleteD1RankData0
import Uniform2754IncompleteD1RankData1
import Uniform2754IncompleteD1RankData2

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Alias29.Alphabet (word)
set_option Elab.async false

def indexedBelow (b i m : ℕ) :=
  if m < 16 then
    if b = 0 then lookup packedRank0 i m else
    if b = 1 then lookup packedRank1 i m else
    if b = 2 then lookup packedRank2 i m else below b (word (alphabet b) i) m
  else below b (word (alphabet b) i) m

theorem indexedBelowEq {b i : ℕ} (hi : i < wordCount b) (m : ℕ) :
    indexedBelow b i m = below b (word (alphabet b) i) m := by
  unfold indexedBelow
  split
  · rename_i hm
    split
    · subst b
      exact rankLookup0 _ _ hi hm
    split
    · subst b
      exact rankLookup1 _ _ hi hm
    split
    · subst b
      exact rankLookup2 _ _ hi hm
    rfl
  rfl

def fastRankCount (b fail : ℕ) (masks : List ℕ) : ℤ :=
  let required := masks.foldl (· ||| ·) 0
  let subsets := (List.range 16).filter fun d =>
    (d &&& required) == d && (d &&& fail) == 0
  let cost (d : ℕ) : ℕ :=
    ((List.range (wordCount b)).map fun i =>
      (masks.map fun m => indexedBelow b i (m &&& (d ||| fail))).prod).sum
  (subsets.map fun d =>
    let size := ((List.range 4).filter (fun i => d.testBit i)).length
    (-1 : ℤ)^size * cost d).sum

theorem fastRankEq (b fail : ℕ) (masks : List ℕ) :
    fastRankCount b fail masks = rankCount b fail masks := by
  simp only [fastRankCount,rankCount,choices,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  congr 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply,indexedBelowEq (List.mem_range.mp hi)]

#print axioms fastRankEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
