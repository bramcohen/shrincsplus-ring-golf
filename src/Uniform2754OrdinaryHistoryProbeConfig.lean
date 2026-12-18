import Uniform2754OrdinaryHistoryProbeEarn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

structure Config (j : ℕ) (b : Bool) where
  U : Finset Probe
  T : Finset Probe
  W : Probe → ℚ
  unit : ∀ q ∈ U,1 ≤ W q
  legal : ∀ q ∈ U,selected j b q
  specific : ∀ q ∈ T,selected j b q

namespace Config
variable {j : ℕ} {b : Bool} (S : Config j b) (k : Fin 3) (r : Ticket)

def earn := Factors.family S.U (fun q => smooth k r (compileProbe k j r q) (S.W q))
def fee (A : Finset Probe) := (S.earn k r).times (smooth k r (batchAtoms k j r b A) 0)

theorem priceOne (hj : j<44) (A : Finset Probe) (hA : A ⊆ S.T) (a : Ticket) :
    (S.fee k r A).amount k a = (S.earn k r).amount k a * Masks.ind (avoids k j r b a A) := by
  rw [fee,Factors.timesEq,silence k r _ j a (validBatch k j r b A hj
    (fun q hq => S.specific q (hA hq))),batchIff]

theorem pay (hj : j<44) (a : Ticket) :
    rewarded k j r b S.W S.U a ≤ (S.fee k r ∅).amount k a := by
  rw [priceOne S k r hj _ (empty_subset _) a,earn,Factors.familyEq]
  unfold rewarded
  split
  · rename_i h
    simp [Masks.ind,avoids,h]
  rename_i h
  rw [Masks.ind,if_pos (by simp [avoids,h]),mul_one]
  exact prod_le_prod (fun q hq => by split;exact zero_le_one.trans (S.unit _ hq);exact zero_le_one)
    (fun q hq => testBoost k j r b hj q (S.legal _ hq) _ (S.unit _ hq) a)

def toHybrid (hj : j<44) : Hybrid k j r b where
  U := S.U
  T := S.T
  W := S.W
  F := S.fee k r ∅
  cost := S.fee k r
  unit := S.unit
  legal := S.legal
  specific := S.specific
  localPay := S.pay k r hj
  exactFee := by
    intro A hA a
    rw [priceOne S k r hj _ hA,priceOne S k r hj _ (empty_subset _) a]
    unfold noHits avoids
    by_cases h : probe k j r a (.early j b) <;> simp [Masks.ind,h]

end Config
theorem compareConfig (k : Fin 3) (j : ℕ) (hj : j<44) (n : ℕ)
    (S : Ticket → ∀ b,Config j b) :
    occurrenceCost (deepAt j) k n ≤ Load.unitCap k *
      avg (fun r => ∑ b,((S r b).toHybrid k r hj).priceAll n) := by
  rw [expandOrdinary]
  exact mul_le_mul_of_nonneg_left (avgMono fun r =>
    hybridUpper (fun b => (S r b).toHybrid k r hj) hj n) (Load.capPos k)

#print axioms compareConfig
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
