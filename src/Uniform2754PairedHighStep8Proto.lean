import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighRun

/-!
Pure-kernel `decide +kernel` check of all 24 `Step8` slices (`q = 73`, `b = 8`)
via `scalarRunHit` (zero Mathlib imports, `< 620`-bit polynomial coefficients,
eliminating the `slab * forward` big-integer OOM).
-/

namespace Alias29.PairLite.Tape.P2Kernel.Step8ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_s8k0f0 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 0 6 0 = true := by decide +kernel
theorem k_s8k0f1 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 0 6 1 = true := by decide +kernel
theorem k_s8k0f2 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 0 6 2 = true := by decide +kernel
theorem k_s8k6f0 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 6 6 0 = true := by decide +kernel
theorem k_s8k6f1 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 6 6 1 = true := by decide +kernel
theorem k_s8k6f2 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 6 6 2 = true := by decide +kernel
theorem k_s8k12f0 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 12 6 0 = true := by decide +kernel
theorem k_s8k12f1 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 12 6 1 = true := by decide +kernel
theorem k_s8k12f2 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 12 6 2 = true := by decide +kernel
theorem k_s8k18f0 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 18 6 0 = true := by decide +kernel
theorem k_s8k18f1 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 18 6 1 = true := by decide +kernel
theorem k_s8k18f2 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 18 6 2 = true := by decide +kernel
theorem k_s8k24f0 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 24 9 0 = true := by decide +kernel
theorem k_s8k24f1 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 24 9 1 = true := by decide +kernel
theorem k_s8k24f2 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 24 9 2 = true := by decide +kernel
theorem k_s8k33f0 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 33 9 0 = true := by decide +kernel
theorem k_s8k33f1 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 33 9 1 = true := by decide +kernel
theorem k_s8k33f2 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 33 9 2 = true := by decide +kernel
theorem k_s8k42f0 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 42 14 0 = true := by decide +kernel
theorem k_s8k42f1 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 42 14 1 = true := by decide +kernel
theorem k_s8k42f2 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 42 14 2 = true := by decide +kernel
theorem k_s8k56f0 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 56 18 0 = true := by decide +kernel
theorem k_s8k56f1 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 56 18 1 = true := by decide +kernel
theorem k_s8k56f2 : scalarRunHit 16 8 73 (expand P2Kernel.w9) P2Kernel.z8 56 18 2 = true := by decide +kernel
#print axioms k_s8k56f2

end Alias29.PairLite.Tape.P2Kernel.Step8ProtoKernel
