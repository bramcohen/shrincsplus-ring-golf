import Uniform2754IncompleteD1RankPriceData0
import Uniform2754IncompleteD1RankPriceData1
import Uniform2754IncompleteD1RankPriceData2

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def priceAmount (b key : ℕ) :=
  if b = 0 then amountValue0 key else if b = 1 then amountValue1 key else amountValue2 key

theorem priceAmountEq {b : ℕ} (hb : b ≤ 2) (key : ℕ) : priceAmount b key = quoteKey b key := by
  rw [priceAmount]
  split
  · rename_i h
    rw [amountValueEq0,numericQuoteEq (by decide : 0 ≤ 2),h]
  split
  · rename_i h
    rw [amountValueEq1,numericQuoteEq (by decide : 1 ≤ 2),h]
  rw [amountValueEq2,numericQuoteEq (by decide : 2 ≤ 2),show b = 2 by omega]

def indexedQuote (b fail : ℕ) (ms : List ℕ) :=
  let key := 16 * encodeMasks ms + fail
  if b ≤ 2 ∧ key%16 = fail ∧ decodeMasks 7 (key/16) = ms then priceAmount b key
  else cachedQuote b fail ms

theorem indexedQuoteEq (b fail : ℕ) (ms : List ℕ) :
    indexedQuote b fail ms = cachedQuote b fail ms := by
  unfold indexedQuote
  dsimp only
  split
  · rename_i h
    rw [priceAmountEq h.1,quoteKey,h.2.1,h.2.2]
  rfl

#print axioms indexedQuoteEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
