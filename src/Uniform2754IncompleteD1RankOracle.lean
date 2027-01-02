import Uniform2754IncompleteD1RankFast
import Uniform2754IncompleteD1RankOrder
import Uniform2754IncompleteD1RankAmount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def tablePrice (t : ℕ) (last : Bool) (masks : List ℕ) : ℕ :=
  if masks.isEmpty then unit else
  let b := t/4
  let fail := if last then 2^(t%4) else 0
  ceilDiv ((fastRankCount b fail masks).toNat * unit) (wordCount b ^ (masks.length+1))

theorem tablePriceEq (t : ℕ) (last : Bool) (masks : List ℕ) :
    tablePrice t last masks = rankPrice t last masks := by
  simp only [tablePrice,rankPrice,fastRankEq]

def priceDate (t : ℕ) := if 8 ≤ t ∧ t < 32 then 8+t%4 else t

theorem canonicalPrice (t : ℕ) (last : Bool) (masks : List ℕ) :
    tablePrice (priceDate t) last masks.mergeSort = rankPrice t last masks := by
  rw [tablePriceEq,rankSorted,priceDate]
  split
  · rename_i h
    exact (rankMiddle h.1 h.2 _ _).symm
  rfl

end LoadFamily
end Prefix
end
noncomputable section
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def rankOracle (t : ℕ) (last : Bool) (ms : List ℕ) :=
  let date := priceDate t
  indexedQuote (date/4) (if last then 2^(date%4) else 0) ms.mergeSort

theorem rankOracleEq : rankOracle = rankPrice := by
  funext t last ms
  unfold rankOracle
  dsimp only
  rw [indexedQuoteEq,cachedQuoteEq,←tablePriceEq,canonicalPrice]

/-- The forward evaluator can keep its sorted masks in packed form. -/
def rankAtKey (t : ℕ) (last : Bool) (x : ℕ) :=
  let u := priceDate t
  priceAmount (u/4) (16*x + if last then 2^(u%4) else 0)

theorem rankAtKeyEq {t : ℕ} (ht : t < 32) (last : Bool) (x : ℕ) :
    rankAtKey t last x = rankPrice t last (decodeMasks 7 x) := by
  have small : priceDate t / 4 ≤ 2 := by unfold priceDate; split <;> omega
  let fail := if last then 2^(priceDate t%4) else 0
  have hf : fail < 16 := by
    unfold fail
    split
    · change 2^(priceDate t%4) < (2:ℕ)^4
      exact Nat.pow_lt_pow_right (by decide) (show priceDate t%4 < 4 by omega)
    decide
  change priceAmount (priceDate t/4) (16*x+fail) = _
  rw [priceAmountEq small,quoteKey,show (16*x+fail)%16 = fail by omega,
    show (16*x+fail)/16 = x by omega]
  unfold fail
  rw [cachedQuoteEq]
  unfold priceDate
  split
  · rename_i h
    exact (rankMiddle h.1 h.2 _ _).symm
  rfl

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
