import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighRun

/-!
Pure-kernel `decide +kernel` check of all 24 `Step7` slices (`q = 73`, `b = 7`)
via `scalarRunHit` (zero Mathlib imports, `< 620`-bit polynomial coefficients,
eliminating the `slab * forward` big-integer OOM).
-/

namespace Alias29.PairLite.Tape.P2Kernel.Step7ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_s7k0f0 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 0 6 0 = true := by decide +kernel
theorem k_s7k0f1 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 0 6 1 = true := by decide +kernel
theorem k_s7k0f2 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 0 6 2 = true := by decide +kernel
theorem k_s7k6f0 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 6 6 0 = true := by decide +kernel
theorem k_s7k6f1 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 6 6 1 = true := by decide +kernel
theorem k_s7k6f2 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 6 6 2 = true := by decide +kernel
theorem k_s7k12f0 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 12 6 0 = true := by decide +kernel
theorem k_s7k12f1 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 12 6 1 = true := by decide +kernel
theorem k_s7k12f2 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 12 6 2 = true := by decide +kernel
theorem k_s7k18f0 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 18 6 0 = true := by decide +kernel
theorem k_s7k18f1 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 18 6 1 = true := by decide +kernel
theorem k_s7k18f2 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 18 6 2 = true := by decide +kernel
theorem k_s7k24f0 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 24 9 0 = true := by decide +kernel
theorem k_s7k24f1 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 24 9 1 = true := by decide +kernel
theorem k_s7k24f2 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 24 9 2 = true := by decide +kernel
theorem k_s7k33f0 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 33 9 0 = true := by decide +kernel
theorem k_s7k33f1 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 33 9 1 = true := by decide +kernel
theorem k_s7k33f2 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 33 9 2 = true := by decide +kernel
theorem k_s7k42f0 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 42 14 0 = true := by decide +kernel
theorem k_s7k42f1 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 42 14 1 = true := by decide +kernel
theorem k_s7k42f2 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 42 14 2 = true := by decide +kernel
theorem k_s7k56f0 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 56 18 0 = true := by decide +kernel
theorem k_s7k56f1 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 56 18 1 = true := by decide +kernel
theorem k_s7k56f2 : scalarRunHit 16 7 73 (expand P2Kernel.w8) P2Kernel.z7 56 18 2 = true := by decide +kernel
#print axioms k_s7k56f2

end Alias29.PairLite.Tape.P2Kernel.Step7ProtoKernel
