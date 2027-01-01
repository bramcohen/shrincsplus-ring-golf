import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighBatch

/-! Pure-kernel `decide +kernel` check of all 9 `S10K45` slices (`u = 16`, `q = 73`, `b = 10`) via `scalarRunHit`. -/
namespace Alias29.PairLite.Tape.P2Kernel.S10K45ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_s10k45f0 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 45 10 0 = true := by decide +kernel
theorem k_s10k45f1 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 45 10 1 = true := by decide +kernel
theorem k_s10k45f2 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 45 10 2 = true := by decide +kernel
theorem k_s10k55f0 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 55 10 0 = true := by decide +kernel
theorem k_s10k55f1 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 55 10 1 = true := by decide +kernel
theorem k_s10k55f2 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 55 10 2 = true := by decide +kernel
theorem k_s10k65f0 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 65 9 0 = true := by decide +kernel
theorem k_s10k65f1 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 65 9 1 = true := by decide +kernel
theorem k_s10k65f2 : scalarRunHit 16 10 73 (expand P2Kernel.w11) P2Kernel.z10 65 9 2 = true := by decide +kernel
#print axioms k_s10k65f2

end Alias29.PairLite.Tape.P2Kernel.S10K45ProtoKernel
