import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighRun

/-!
Pure-kernel `decide +kernel` check of all 24 `StepU64` slices (`u = 64`, `q = 73`, `b = 1`)
via `scalarRunHit` (zero Mathlib imports, `< 620`-bit polynomial coefficients,
eliminating the `26.12 GiB` `slab * forward` big-integer OOM).
-/

namespace Alias29.PairLite.Tape.P2Kernel.StepU64ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_sU64k0f0 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 0 6 0 = true := by decide +kernel
theorem k_sU64k0f1 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 0 6 1 = true := by decide +kernel
theorem k_sU64k0f2 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 0 6 2 = true := by decide +kernel
theorem k_sU64k6f0 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 6 6 0 = true := by decide +kernel
theorem k_sU64k6f1 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 6 6 1 = true := by decide +kernel
theorem k_sU64k6f2 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 6 6 2 = true := by decide +kernel
theorem k_sU64k12f0 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 12 6 0 = true := by decide +kernel
theorem k_sU64k12f1 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 12 6 1 = true := by decide +kernel
theorem k_sU64k12f2 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 12 6 2 = true := by decide +kernel
theorem k_sU64k18f0 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 18 6 0 = true := by decide +kernel
theorem k_sU64k18f1 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 18 6 1 = true := by decide +kernel
theorem k_sU64k18f2 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 18 6 2 = true := by decide +kernel
theorem k_sU64k24f0 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 24 9 0 = true := by decide +kernel
theorem k_sU64k24f1 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 24 9 1 = true := by decide +kernel
theorem k_sU64k24f2 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 24 9 2 = true := by decide +kernel
theorem k_sU64k33f0 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 33 9 0 = true := by decide +kernel
theorem k_sU64k33f1 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 33 9 1 = true := by decide +kernel
theorem k_sU64k33f2 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 33 9 2 = true := by decide +kernel
theorem k_sU64k42f0 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 42 14 0 = true := by decide +kernel
theorem k_sU64k42f1 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 42 14 1 = true := by decide +kernel
theorem k_sU64k42f2 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 42 14 2 = true := by decide +kernel
theorem k_sU64k56f0 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 56 18 0 = true := by decide +kernel
theorem k_sU64k56f1 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 56 18 1 = true := by decide +kernel
theorem k_sU64k56f2 : scalarRunHit 64 1 73 (expand P2Kernel.w2) P2Kernel.zU64 56 18 2 = true := by decide +kernel
#print axioms k_sU64k56f2

end Alias29.PairLite.Tape.P2Kernel.StepU64ProtoKernel
