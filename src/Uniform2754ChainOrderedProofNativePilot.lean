import Uniform2754ChainOrderedProofNativeInvoices
import Uniform2754ChainOrderedProofNativeMemo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}



variable {k : Fin 3} {p : Fin 44} {Y : Pay}



set_option exponentiation.threshold 10000
set_option Elab.async false
set_option pp.maxSteps 500
namespace Pilot

theorem terminal44 : ⌈(2:ℚ)^72*Census.coefficient 43 3 0 0⌉₊ = 0x11202f3e4d5c6b7a8a := by decide +kernel

def ordinary : Census.Tick := ⟨2049,1,1,1⟩
def promoted : Census.Tick := ⟨2052,16,4,8⟩
def active : Census.Tick := ⟨2052,8,4,8⟩

def run (q : Census.Tick) := Census.tickRun
  (fun c r => ⌈(2:ℚ)^72*Census.coefficient 43 3 c r⌉₊) [q,ordinary,ordinary] 3 0 0

theorem quickCoarse : run promoted = 8 * 0x11202f3e4d5c6b7a8a := by decide +kernel
theorem quickFine : run active = 8 * 0x11202f3e4d5c6b7a8a := by decide +kernel

#print axioms terminal44
#print axioms quickCoarse
#print axioms quickFine
end Pilot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
