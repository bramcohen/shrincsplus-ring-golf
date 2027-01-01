import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighBatch

/-! Pure-kernel `decide +kernel` check of all 9 `S10K24` slices (`u = 16`, `q = 73`, `b = 10`) via `scalarRunHit`. -/
namespace Alias29.PairLite.Tape.P2Kernel.S10K24ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_s10k24f0 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 24 7 0 = true := by decide +kernel
theorem k_s10k24f1 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 24 7 1 = true := by decide +kernel
theorem k_s10k24f2 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 24 7 2 = true := by decide +kernel
theorem k_s10k31f0 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 31 7 0 = true := by decide +kernel
theorem k_s10k31f1 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 31 7 1 = true := by decide +kernel
theorem k_s10k31f2 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 31 7 2 = true := by decide +kernel
theorem k_s10k38f0 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 38 7 0 = true := by decide +kernel
theorem k_s10k38f1 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 38 7 1 = true := by decide +kernel
theorem k_s10k38f2 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 38 7 2 = true := by decide +kernel
#print axioms k_s10k38f2

end Alias29.PairLite.Tape.P2Kernel.S10K24ProtoKernel
