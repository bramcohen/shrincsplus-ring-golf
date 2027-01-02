import Uniform2754IncompleteD1RankInsert
import Uniform2754IncompleteD1RankCacheData0
import Uniform2754IncompleteD1RankCacheData1
import Uniform2754IncompleteD1RankCacheData2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def projectKey (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x =>
    if Nat.beq x 0 then 0 else
    let m := (x%16) &&& d
    let rest := projectKey d n (x/16)
    if Nat.beq m 0 then rest else insertMask m n rest

def projected (d n x : ℕ) :=
  ((decodeMasks n x).map fun m => m &&& d).filter (· != 0)

theorem decodeLength (n x : ℕ) : (decodeMasks n x).length ≤ n := by
  induction n generalizing x with
  | zero => simp [decodeMasks]
  | succ n ih =>
    rw [decodeMasks]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem projectedLength (d n x : ℕ) : (projected d n x).length ≤ n := by
  apply List.length_filter_le _ _ |>.trans
  rw [List.length_map]
  exact decodeLength _ _

theorem decodeSmall (n x a : ℕ) (ha : a ∈ decodeMasks n x) : a < 16 := by
  induction n generalizing x with
  | zero => simp [decodeMasks] at ha
  | succ n ih =>
    rw [decodeMasks] at ha
    split at ha
    · contradiction
    rcases List.mem_cons.mp ha with rfl | ht
    · exact Nat.mod_lt _ (by decide)
    exact ih _ ht

theorem projectedGood (d n x : ℕ) (m : ℕ) (h : m ∈ projected d n x) :
    m ≠ 0 ∧ m < 16 := by
  obtain ⟨h,ne⟩ := List.mem_filter.mp h
  refine ⟨by simpa using ne,?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact lt_of_le_of_lt Nat.and_le_left (decodeSmall n x a ha)

theorem projectKeyEq (d n x : ℕ) :
    ∃ ms, List.Perm ms (projected d n x) ∧ projectKey d n x = encodeMasks ms := by
  induction n generalizing x with
  | zero => exact ⟨[],List.Perm.refl _,rfl⟩
  | succ n ih =>
    by_cases zero : x = 0
    · subst x
      exact ⟨[],List.Perm.refl _,rfl⟩
    obtain ⟨ms,p,e⟩ := ih (x/16)
    have l : ms.length ≤ n := p.length_eq.trans_le (projectedLength _ _ _)
    have g (a) (ha : a ∈ ms) := (projectedGood _ _ _ a (p.mem_iff.mp ha)).2
    rw [projectKey,if_neg (by simpa [Nat.beq_eq] using zero)]
    unfold projected
    rw [decodeMasks,if_neg zero,List.map_cons,List.filter_cons]
    dsimp only
    by_cases h : (x%16 &&& d) = 0
    · refine ⟨ms,?_,?_⟩
      · simpa [h,projected] using p
      · simpa [h,Nat.beq_eq] using e
    obtain ⟨ys,q,r⟩ := insertMaskEq (x%16 &&& d) l g
    refine ⟨ys,?_,?_⟩
    · simpa [h,projected] using q.trans (p.cons _)
    · simpa [Nat.beq_eq,h,e] using r

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def keyUnion : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | n+1, x, a =>
    if Nat.beq x 0 then a else keyUnion n (x/16) (a ||| (x%16))

def keyLength : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => if Nat.beq x 0 then 0 else Nat.succ (keyLength n (x/16))

theorem keyUnionEq (n x a : ℕ) :
    keyUnion n x a = (decodeMasks n x).foldl (· ||| ·) a := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    by_cases h : x = 0
    · subst x; rfl
    simp only [keyUnion,decodeMasks,Nat.beq_eq,h,if_false,List.foldl_cons,ih]

theorem keyLengthEq (n x : ℕ) :
    keyLength n x = (decodeMasks n x).length := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : x = 0
    · subst x; rfl
    simp only [keyLength,decodeMasks,Nat.beq_eq,h,if_false,List.length_cons,ih]

def signBit (d : ℕ) : ℤ := if (0x6996:ℕ).testBit d then -1 else 1

theorem signBitEq (d : ℕ) (h : d < 16) :
    signBit d = (-1 : ℤ)^((List.range 4).filter (fun i => d.testBit i)).length := by
  interval_cases d <;> decide

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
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

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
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

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def zeros (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x =>
    if Nat.beq x 0 then 0 else
    Nat.add (zeros d n (x/16)) (if ((x%16) &&& d) == 0 then 1 else 0)

theorem zerosEq (d n x : ℕ) :
    zeros d n x = ((decodeMasks n x).map fun m => m &&& d).count 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : x = 0
    · subst x; rfl
    rw [zeros,decodeMasks,if_neg h,List.map_cons,List.count_cons]
    rw [if_neg (by simpa [Nat.beq_eq] using h),ih]
    rfl

theorem maskCostPerm (b : ℕ) {xs ys : List ℕ} (p : xs.Perm ys) :
    maskCost b xs = maskCost b ys := by
  unfold maskCost
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact (p.map _).prod_eq

def keyCost (b d n x : ℕ) :=
  Nat.mul (wordCount b ^ zeros d n x) (cachedKey b (projectKey d n x))

theorem keyCostEq {b : ℕ} (hb : b ≤ 2) (d n x : ℕ) (hn : n ≤ 8) :
    keyCost b d n x = cachedCost b ((decodeMasks n x).map fun m => m &&& d) := by
  obtain ⟨ms,p,e⟩ := projectKeyEq d n x
  have size := (p.length_eq.trans_le (projectedLength d n x)).trans hn
  have good (a) (h : a ∈ ms) := projectedGood d n x a (p.mem_iff.mp h)
  rw [keyCost,e,cachedKeyEq hb,evalKey,decodeEncode size good,runTotalEq hb,
    rankDataEq b hb _ (fun a h => (good a h).2),zerosEq,cachedCostEq,trimCost b
      ((decodeMasks n x).map fun m => m &&& d)]
  have perm : ms.Perm (trimmed ((decodeMasks n x).map fun m => m &&& d)) :=
    p.trans (List.mergeSort_perm _ _).symm
  rw [maskCostPerm b perm]
  rfl

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def keySum (b x fail required : ℕ) : ℕ → ℤ
  | 0 => 0
  | d+1 =>
    let prev := keySum b x fail required d
    if (d &&& required) == d && (d &&& fail) == 0 then
      prev + signBit d * (keyCost b (d ||| fail) 7 x : ℤ)
    else prev

theorem keySumEq {b : ℕ} (hb : b ≤ 2) (x fail required n : ℕ) (hn : n ≤ 16) :
    keySum b x fail required n =
      (((List.range n).filter fun d =>
        (d &&& required) == d && (d &&& fail) == 0).map fun d =>
          let size := ((List.range 4).filter (fun i => d.testBit i)).length
          (-1 : ℤ)^size * cachedCost b ((decodeMasks 7 x).map fun m =>
            m &&& (d ||| fail))).sum := by
  induction n with
  | zero => rfl
  | succ d ih =>
    rw [keySum,List.range_succ (n := d),List.filter_append,List.map_append,List.sum_append,
      List.filter_cons,ih (by omega)]
    dsimp only
    split
    · rw [keyCostEq hb _ _ _ (by decide),signBitEq d (by omega)]
      simp
    · simp

def numericQuote (b key : ℕ) :=
  let x := key/16
  let fail := key%16
  if Nat.beq x 0 then unit else
  ceilDiv (Nat.mul (keySum b x fail (keyUnion 7 x 0) 16).toNat unit)
    (wordCount b ^ (Nat.succ (keyLength 7 x)))

theorem numericQuoteEq {b : ℕ} (hb : b ≤ 2) (key : ℕ) :
    numericQuote b key = quoteKey b key := by
  rw [numericQuote,quoteKey,cachedQuote]
  rw [keySumEq hb _ _ _ _ le_rfl,keyUnionEq,keyLengthEq]
  by_cases h : key/16 = 0
  · rw [h]; rfl
  have e : (decodeMasks 7 (key/16)).isEmpty = false := by
    rw [decodeMasks,if_neg h]
    rfl
  rw [e,if_neg (by simpa [Nat.beq_eq] using h)]
  rfl

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
