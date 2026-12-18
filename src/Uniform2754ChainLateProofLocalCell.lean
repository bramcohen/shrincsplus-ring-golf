import Uniform2754ChainLateProofFree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem localCell (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val) :
    cell j k i ≤ direct j k i +
      (if needsProjection j i then profileBill j k i (localBill k (i.val+1) j.val) else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj _ (fun _ p _ => localCensus k (Nat.succ_pos i.val) j.isLt p)

theorem localPriceCell (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val)
    (mass : LateCount.Full.Profile → ℚ)
    (upper : needsProjection j i → ∀ p ∈ LateCount.Full.grid (i.val+1),
      localBill k (i.val+1) j.val p ≤ mass p) :
    cell j k i ≤ direct j k i + (if needsProjection j i then profileBill j k i mass else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj mass fun h p m =>
    (localCensus k (Nat.succ_pos i.val) j.isLt p).trans (upper h p m)

#print axioms localCell
#print axioms localPriceCell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
