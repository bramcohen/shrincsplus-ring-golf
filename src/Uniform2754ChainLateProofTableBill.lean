import Uniform2754ChainLateProofTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def tableMass (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile)
    (r : Fin n → ℕ) :=
  if m : r ∈ endSet k x y j p then
    table (edges k x y j r) (oneSlotCost j (chooseRuns m).choose) 0 false else 0

def tableBill (k : Fin 3) (n j : ℕ) (p : Profile) :=
  Load.unitCap k * avg (fun x => avg (fun y : Bucket n =>
    ∑ r ∈ endSet k x y j p, costAt k x y j p r * tableMass k x y j p r))

theorem tableCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ tableBill k n j p ∧ tableBill k n j p ≤ pathBill k n j p := by
  constructor
  · refine le_trans (jointCensus k hn hj p).1 ?_
    unfold jointBill tableBill
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro x
    apply avgMono
    intro y
    apply sum_le_sum
    intro r hr
    rw [jointCharge,tableMass,dif_pos hr,dif_pos hr]
    exact mul_le_mul_of_nonneg_left (tableBounds k x y j r _).1 (chargedEnd hr).1
  · unfold tableBill pathBill
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro x
    apply avgMono
    intro y
    apply sum_le_sum
    intro r hr
    rw [tableMass,physicalMass,dif_pos hr,dif_pos hr]
    exact mul_le_mul_of_nonneg_left (tableBounds k x y j r _).2 (chargedEnd hr).1

#print axioms tableCensus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem tableCell (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val) :
    cell j k i ≤ direct j k i +
      (if needsProjection j i then profileBill j k i (tableBill k (i.val+1) j.val) else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj _ (fun _ p _ => (tableCensus k (Nat.succ_pos i.val) j.isLt p).1)

theorem tablePriceCell (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val)
    (mass : LateCount.Full.Profile → ℚ)
    (upper : needsProjection j i → ∀ p ∈ LateCount.Full.grid (i.val+1),
      tableBill k (i.val+1) j.val p ≤ mass p) :
    cell j k i ≤ direct j k i + (if needsProjection j i then profileBill j k i mass else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj mass fun h p m =>
    ((tableCensus k (Nat.succ_pos i.val) j.isLt p).1).trans (upper h p m)

#print axioms tableCell
#print axioms tablePriceCell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
