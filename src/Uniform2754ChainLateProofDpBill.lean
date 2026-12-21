import Uniform2754ChainLateProofDpWordBankMass
import Uniform2754ChainLateProofRowLimit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Return.OrbitBill
open scoped Classical
noncomputable section
namespace StopCover

def dpMass (k : Fin 3) (n j : ℕ) (coarse : Profile → Bool) (p : Profile) : ℚ :=
  Load.unitCap k * Ranked.initialCost k p (coarse p) (bankCost wordBank) n j

theorem book_le_dpMass (k : Fin 3) {n j : ℕ} (hn : 0 < n) (long : 12 ≤ j)
    (hj : j < 44) (coarse : Profile → Bool) (p : Profile) (hp : p ∈ grid n) :
    mass (book k hn hj) p ≤ dpMass k n j coarse p :=
  Ranked.wordBank_mass k p (coarse p) hn long hj hp

theorem census_le_dpMass (k : Fin 3) {n j : ℕ} (hn : 0 < n) (long : 12 ≤ j)
    (hj : j < 44) (coarse : Profile → Bool) (p : Profile) (hp : p ∈ grid n) :
    census k hn hj p ≤ dpMass k n j coarse p :=
  (census_le_mass k hn hj p).trans (book_le_dpMass k hn long hj coarse p hp)

theorem measured_dpMass (k : Fin 3) {n j h : ℕ} (hn : 0 < n) (long : 12 ≤ j)
    (hj : j < 44) (up : n ≤ 28) (lo : 2 ≤ h) (hh : h ≤ 11) (last : j+h ≤ 46)
    (c : Fin 9) (coarse : Profile → Bool) :
    occurrenceCost (completeClass j h hh c) k n ≤
      projectedBill n j h c (total (grid n) (dpMass k n j coarse) k n j) :=
  measured k hn hj up lo hh last c _ (census_le_dpMass k hn long hj coarse)

#print axioms book_le_dpMass
#print axioms measured_dpMass

#print axioms census_le_dpMass
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section

theorem fromDpMass (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val)
    (coarse : Profile → Bool) :
    cell j k i ≤ direct j k i + (if needsProjection j i then
      profileBill j k i (StopCover.dpMass k (i.val+1) j.val coarse) else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj (StopCover.dpMass k (i.val+1) j.val coarse) fun _ =>
    StopCover.census_le_dpMass k (Nat.succ_pos i.val) (show 12 ≤ j.val by omega) j.isLt coarse

#print axioms fromDpMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
