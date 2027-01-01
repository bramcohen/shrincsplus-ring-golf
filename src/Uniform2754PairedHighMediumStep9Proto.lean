import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighMediumRun

/-!
Pure-kernel `decide +kernel` check of all 15 `MediumStep9` slices (`q = 50`,
`b = 9`) via `scalarRunHit`, enabling an uncached under-24-GiB head-to-head VM
timing and RSS comparison against `Uniform2754PairedHighMediumStep9Base`.
-/

namespace Alias29.PairLite.Tape.P2Kernel.M.ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_s9k0f0 : scalarRunHit 16 9 50 (expand M.w10) M.z9 0 8 0 = true := by decide +kernel
theorem k_s9k0f1 : scalarRunHit 16 9 50 (expand M.w10) M.z9 0 8 1 = true := by decide +kernel
theorem k_s9k0f2 : scalarRunHit 16 9 50 (expand M.w10) M.z9 0 8 2 = true := by decide +kernel
theorem k_s9k8f0 : scalarRunHit 16 9 50 (expand M.w10) M.z9 8 8 0 = true := by decide +kernel
theorem k_s9k8f1 : scalarRunHit 16 9 50 (expand M.w10) M.z9 8 8 1 = true := by decide +kernel
theorem k_s9k8f2 : scalarRunHit 16 9 50 (expand M.w10) M.z9 8 8 2 = true := by decide +kernel
theorem k_s9k16f0 : scalarRunHit 16 9 50 (expand M.w10) M.z9 16 11 0 = true := by decide +kernel
theorem k_s9k16f1 : scalarRunHit 16 9 50 (expand M.w10) M.z9 16 11 1 = true := by decide +kernel
theorem k_s9k16f2 : scalarRunHit 16 9 50 (expand M.w10) M.z9 16 11 2 = true := by decide +kernel
theorem k_s9k27f0 : scalarRunHit 16 9 50 (expand M.w10) M.z9 27 12 0 = true := by decide +kernel
theorem k_s9k27f1 : scalarRunHit 16 9 50 (expand M.w10) M.z9 27 12 1 = true := by decide +kernel
theorem k_s9k27f2 : scalarRunHit 16 9 50 (expand M.w10) M.z9 27 12 2 = true := by decide +kernel
theorem k_s9k39f0 : scalarRunHit 16 9 50 (expand M.w10) M.z9 39 12 0 = true := by decide +kernel
theorem k_s9k39f1 : scalarRunHit 16 9 50 (expand M.w10) M.z9 39 12 1 = true := by decide +kernel
theorem k_s9k39f2 : scalarRunHit 16 9 50 (expand M.w10) M.z9 39 12 2 = true := by decide +kernel
#print axioms k_s9k39f2

end Alias29.PairLite.Tape.P2Kernel.M.ProtoKernel
