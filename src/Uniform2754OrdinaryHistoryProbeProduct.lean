import Uniform2754OrdinaryHistoryProbeBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable {n : ℕ} (k : Fin 3) (j : ℕ) (a : Roster n)

def rankFactor (i : Fin 11) :=
  avg fun p => Masks.ind (blockPass k j a i p)

def panelFee :=
  Masks.ind (fixedTest k j a) * ∏ i,rankFactor k j a i

theorem allWords (hj : j<44) :
    (avg fun w => Masks.ind (deepAt j k n (panelSet a w).1 (panelSet a w).2)) =
      panelFee k j a := by
  have e (w : Panels n) :
      Masks.ind (deepAt j k n (panelSet a w).1 (panelSet a w).2) =
      Masks.ind (fixedTest k j a) * ∏ i,Masks.ind (blockPass k j a i (w i)) := by
    rw [blockRule k j a w hj,←Masks.allProduct (fun i => blockPass k j a i (w i))]
    unfold Masks.ind
    split_ifs <;> simp_all
  simp_rw [e]
  rw [avgTimes,panelProduct (fun i p => Masks.ind (blockPass k j a i p))]
  rfl

theorem conditionRanks (hj : j<44) (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun a : Roster n => panelFee k j a) := by
  rw [occurrenceCost,avgTimes]
  apply congrArg (fun z => Load.unitCap k * z)
  have h := panelAverage (fun x : Roster n => Masks.ind (deepAt j k n x.1 x.2))
  rw [avgProd] at h
  simp_rw [allWords k j _ hj] at h
  exact h

#print axioms allWords
#print axioms conditionRanks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
