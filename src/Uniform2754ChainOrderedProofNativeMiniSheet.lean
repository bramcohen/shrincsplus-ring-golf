import Uniform2754ChainOrderedProofNativeMini
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
open Ending
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

def trimSheet (p : Fin 44) (b : Fin 11) (c u n : ℕ) : Sheet where
  kept := fun i w => toll u b.val n w.k (Packed.detail u b.val n w)
    (Invoice.ready n p n w) (Ending.small c w.k i)
  other := fun i k r => toll u b.val n k (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) (Ending.small c k i)

theorem trimEq (p : Fin 44) (b : Fin 11) (c u n : ℕ) :
    trimSheet p b c u n = Census.readySheet p b c u n := by
  rw [←skimEq]
  simp only [trimSheet,skim,Ending.smallEq]

def estimate (p : Fin 44) (b : Fin 11) (c u n bits : ℕ) (C : Switches) :=
  (entry u n b bits (Census.sourceDeck n u) C (trimSheet p b c u n):ℚ) /
    ((u:ℚ)^n * Packed.scale u b.val n (Invoice.denominator n))
theorem estimateEq (p : Fin 44) (b : Fin 11) (c u n bits : ℕ) (C : Switches) :
    estimate p b c u n bits C=Census.readyTotal p b c u n bits C := by
  rw [estimate,trimEq,Census.readyTotal]
#print axioms trimEq
#print axioms estimateEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
