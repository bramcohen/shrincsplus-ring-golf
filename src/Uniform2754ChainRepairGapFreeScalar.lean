import Uniform2754ChainRepairGapFreeTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace FreeBook
open Coins
def invoice (n t : ℕ) (C : ℕ → ℚ) :=
  ∑ h∈range (n+1),C h * base t 40 ^ h * (n.descFactorial h:ℚ)

theorem unmarked (n t h : ℕ) : priceLabels n t 40 h integerScale ∅ = n.descFactorial h := by
  rw [priceLabels,add_eq_left]
  refine sum_eq_zero fun r hr => ?_
  have e : powersetCard r (∅ : Finset Spot) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hz
    have u := card_le_card hsub
    rw [card_empty] at u
    have := (mem_Icc.mp hr).1
    omega
  simp [subsetCost,e]

theorem full {a : ℕ} (ha : a ≤ 29) (n t : ℕ) (C : ℕ → ℚ) :
    continuation n a t C = invoice n t C := by
  have p : price 1 40 a = 1 := by
    rw [price,min_eq_left (by omega)]
    norm_num
  simp only [continuation,invoice,totalCensus,unmarked,p,one_mul]

theorem projected {v : ℕ → ℕ} (cert : Plan.Projected n 40 v) :
    landingCeiling (Coins.Forty.on40 n k) (Coins.Integers.census v) := by
  cases cert with
  | last Y e u proj =>
    exact Forty.at40 (Coins.Integers.rates40 Y _ Coins.Integers.keys u _ proj e)
#print axioms projected
end FreeBook
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

