import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighRun

/-!
Pure-kernel `decide +kernel` check of all 24 `Step9` slices (`q = 73`, `b = 9`)
via `scalarRunHit` (zero Mathlib imports, `< 620`-bit polynomial coefficients,
eliminating the `37.98 GiB` `slab * forward` big-integer allocation).
-/

namespace Alias29.PairLite.Tape.P2Kernel.Step9ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_s9k0f0 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 0 6 0 = true := by decide +kernel
theorem k_s9k0f1 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 0 6 1 = true := by decide +kernel
theorem k_s9k0f2 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 0 6 2 = true := by decide +kernel
theorem k_s9k6f0 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 6 6 0 = true := by decide +kernel
theorem k_s9k6f1 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 6 6 1 = true := by decide +kernel
theorem k_s9k6f2 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 6 6 2 = true := by decide +kernel
theorem k_s9k12f0 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 12 6 0 = true := by decide +kernel
theorem k_s9k12f1 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 12 6 1 = true := by decide +kernel
theorem k_s9k12f2 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 12 6 2 = true := by decide +kernel
theorem k_s9k18f0 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 18 6 0 = true := by decide +kernel
theorem k_s9k18f1 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 18 6 1 = true := by decide +kernel
theorem k_s9k18f2 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 18 6 2 = true := by decide +kernel
theorem k_s9k24f0 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 24 9 0 = true := by decide +kernel
theorem k_s9k24f1 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 24 9 1 = true := by decide +kernel
theorem k_s9k24f2 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 24 9 2 = true := by decide +kernel
theorem k_s9k33f0 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 33 9 0 = true := by decide +kernel
theorem k_s9k33f1 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 33 9 1 = true := by decide +kernel
theorem k_s9k33f2 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 33 9 2 = true := by decide +kernel
theorem k_s9k42f0 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 42 14 0 = true := by decide +kernel
theorem k_s9k42f1 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 42 14 1 = true := by decide +kernel
theorem k_s9k42f2 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 42 14 2 = true := by decide +kernel
theorem k_s9k56f0 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 56 18 0 = true := by decide +kernel
theorem k_s9k56f1 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 56 18 1 = true := by decide +kernel
theorem k_s9k56f2 : scalarRunHit 16 9 73 (expand P2Kernel.w10) P2Kernel.z9 56 18 2 = true := by decide +kernel
#print axioms k_s9k56f2

end Alias29.PairLite.Tape.P2Kernel.Step9ProtoKernel
