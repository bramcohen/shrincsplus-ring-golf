import Uniform2754ChainPrefixProofAligned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)
local notation "creditS" => Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit


variable {b : Fin 11} {c : ℕ} {p : Fin 44} {m : Fin 9} {K : Type} [DecidableEq K]



open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse


open Mixed


open Mixed.Packed


open Mixed.Ending



open Mixed.Ending.Invoice (Cert)



open Mixed.Kernel


theorem combinedCost (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) :
    (∑ p, Late.PooledRows.charge k i p) ≤
      combinedCharge bits k i C + ∑ p ∈ activeDates, residual k i p := by
  refine le_trans ?_ (add_le_add (allDates bits k i C) le_rfl)
  rw [←sum_add_distrib,activeDates,sum_filter]
  apply sum_le_sum
  intro p _
  unfold Late.PooledRows.charge residual
  split
  · rename_i h
    rw [←add_assoc]
    exact Late.jointCell p k i h
  exact le_rfl

theorem combinedFit (bits : ℕ) (C : Fin 3 → Fin 28 → Switches)
    (a r : Fin 3 → Fin 28 → ℕ)
    (ok : (∑ k, ∑ i, (a k i + r k i)) ≤ 870209284)
    (d : ∀ k (i : Fin 28), 3 ≤ i.val+1 → combinedCharge bits k i (C k i) ≤ a k i)
    (f : ∀ k (i : Fin 28), 3 ≤ i.val+1 →
      (∑ p ∈ activeDates, residual k i p) ≤ r k i) :
    Edge.late * 10^6 ≤ batchedTargets.late := by
  apply Late.PooledRows.fit (fun k i => a k i+r k i) ok
  intro k i hi
  rw [Nat.cast_add]
  exact (combinedCost bits k i (C k i)).trans (add_le_add (d _ _ hi) (f _ _ hi))

#print axioms combinedFit
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
