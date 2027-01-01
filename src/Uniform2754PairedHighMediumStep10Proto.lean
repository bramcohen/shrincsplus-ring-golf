import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighMediumRun

/-! Pure-kernel `decide +kernel` check of all 15 `MediumStep10` slices (`u = 16`, `q = 50`, `b = 10`) via `scalarRunHit`. -/
namespace Alias29.PairLite.Tape.P2Kernel.M.MediumStep10ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_s10k0f0 : scalarRunHit 16 10 50 (expand M.w11) M.z10 0 8 0 = true := by decide +kernel
theorem k_s10k0f1 : scalarRunHit 16 10 50 (expand M.w11) M.z10 0 8 1 = true := by decide +kernel
theorem k_s10k0f2 : scalarRunHit 16 10 50 (expand M.w11) M.z10 0 8 2 = true := by decide +kernel
theorem k_s10k8f0 : scalarRunHit 16 10 50 (expand M.w11) M.z10 8 8 0 = true := by decide +kernel
theorem k_s10k8f1 : scalarRunHit 16 10 50 (expand M.w11) M.z10 8 8 1 = true := by decide +kernel
theorem k_s10k8f2 : scalarRunHit 16 10 50 (expand M.w11) M.z10 8 8 2 = true := by decide +kernel
theorem k_s10k16f0 : scalarRunHit 16 10 50 (expand M.w11) M.z10 16 11 0 = true := by decide +kernel
theorem k_s10k16f1 : scalarRunHit 16 10 50 (expand M.w11) M.z10 16 11 1 = true := by decide +kernel
theorem k_s10k16f2 : scalarRunHit 16 10 50 (expand M.w11) M.z10 16 11 2 = true := by decide +kernel
theorem k_s10k27f0 : scalarRunHit 16 10 50 (expand M.w11) M.z10 27 12 0 = true := by decide +kernel
theorem k_s10k27f1 : scalarRunHit 16 10 50 (expand M.w11) M.z10 27 12 1 = true := by decide +kernel
theorem k_s10k27f2 : scalarRunHit 16 10 50 (expand M.w11) M.z10 27 12 2 = true := by decide +kernel
theorem k_s10k39f0 : scalarRunHit 16 10 50 (expand M.w11) M.z10 39 12 0 = true := by decide +kernel
theorem k_s10k39f1 : scalarRunHit 16 10 50 (expand M.w11) M.z10 39 12 1 = true := by decide +kernel
theorem k_s10k39f2 : scalarRunHit 16 10 50 (expand M.w11) M.z10 39 12 2 = true := by decide +kernel
#print axioms k_s10k39f2

end Alias29.PairLite.Tape.P2Kernel.M.MediumStep10ProtoKernel
