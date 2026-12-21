import Uniform2754IncompleteD1RankKeyFields
import Uniform2754IncompleteD1RankKeyCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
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

#print axioms numericQuoteEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
