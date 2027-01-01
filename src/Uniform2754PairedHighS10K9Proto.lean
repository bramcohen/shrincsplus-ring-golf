import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighBatch

/-! Pure-kernel `decide +kernel` check of all 9 `S10K9` slices (`u = 16`, `q = 73`, `b = 10`) via `scalarRunHit`. -/
namespace Alias29.PairLite.Tape.P2Kernel.S10K9ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_s10k9f0 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 9 5 0 = true := by decide +kernel
theorem k_s10k9f1 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 9 5 1 = true := by decide +kernel
theorem k_s10k9f2 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 9 5 2 = true := by decide +kernel
theorem k_s10k14f0 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 14 5 0 = true := by decide +kernel
theorem k_s10k14f1 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 14 5 1 = true := by decide +kernel
theorem k_s10k14f2 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 14 5 2 = true := by decide +kernel
theorem k_s10k19f0 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 19 5 0 = true := by decide +kernel
theorem k_s10k19f1 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 19 5 1 = true := by decide +kernel
theorem k_s10k19f2 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 19 5 2 = true := by decide +kernel
#print axioms k_s10k19f2

end Alias29.PairLite.Tape.P2Kernel.S10K9ProtoKernel
