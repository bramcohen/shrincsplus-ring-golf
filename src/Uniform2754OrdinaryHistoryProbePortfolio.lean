import Uniform2754OrdinaryHistoryProbeConfig
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


abbrev Portfolio := ∀ (_ : Fin 3) (_ : Fin 28) (j : Fin 44) (_ : Ticket) (b : Bool),Config j.val b

def published (S : Portfolio) (j : Fin 44) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else if covers j then 0 else
    Load.unitCap k *
    avg (fun r => ∑ b,((S k i j r b).toHybrid k r j.isLt).priceAll (i.val+1))

theorem configBound (S : Portfolio) (j : Fin 44) :
    tableCost (remaining j) ≤ tableCost (published S j) := by
  apply tableMono
  intro k i
  unfold remaining published
  split_ifs <;> first | exact le_rfl | skip
  exact compareConfig k j.val j.isLt _ (S k i j)

def costPortfolio (S : Portfolio) := ∑ j : Fin 44,tableCost (published S j)

theorem portfolioBound (S : Portfolio) : tableCost otherLayers ≤ costPortfolio S := by
  rw [remainingSum]
  exact sum_le_sum (fun j _ => configBound S j)

theorem pricedPortfolio (choose : Guide) (S : Portfolio) {x y : ℚ}
    (new : tableCost (keptLayers (timedComputed choose) 26) ≤ x/10^6)
    (rest : costPortfolio S ≤ y/10^6) :
    smallBill deepRate ≤ (x+y+123/1000)/10^6 :=
  timed26 choose new ((portfolioBound S).trans rest)

def allExact : Portfolio := fun _ _ j _ b =>
  { U := ∅
    T := probes j.val b
    W := fun _ => 1
    legal := by simp
    unit := by simp
    specific := fun q h => (allProbes j.val b q).mp h }

#print axioms portfolioBound
#print axioms pricedPortfolio
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
