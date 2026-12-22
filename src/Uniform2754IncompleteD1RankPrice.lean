import Uniform2754IncompleteD1RankFast
import Uniform2754IncompleteD1RankOrder

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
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

#print axioms canonicalPrice
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
