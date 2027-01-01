import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighMediumRun

/-! Pure-kernel `decide +kernel` check of all 15 `MediumStepU16` slices (`u = 16`, `q = 50`, `b = 1`) via `scalarRunHit`. -/
namespace Alias29.PairLite.Tape.P2Kernel.M.MediumStepU16ProtoKernel
open Alias29.PairLite.Tape.P2Kernel

set_option maxHeartbeats 80000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem k_sU16k0f0 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 0 8 0 = true := by decide +kernel
theorem k_sU16k0f1 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 0 8 1 = true := by decide +kernel
theorem k_sU16k0f2 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 0 8 2 = true := by decide +kernel
theorem k_sU16k8f0 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 8 8 0 = true := by decide +kernel
theorem k_sU16k8f1 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 8 8 1 = true := by decide +kernel
theorem k_sU16k8f2 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 8 8 2 = true := by decide +kernel
theorem k_sU16k16f0 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 16 11 0 = true := by decide +kernel
theorem k_sU16k16f1 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 16 11 1 = true := by decide +kernel
theorem k_sU16k16f2 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 16 11 2 = true := by decide +kernel
theorem k_sU16k27f0 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 27 12 0 = true := by decide +kernel
theorem k_sU16k27f1 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 27 12 1 = true := by decide +kernel
theorem k_sU16k27f2 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 27 12 2 = true := by decide +kernel
theorem k_sU16k39f0 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 39 12 0 = true := by decide +kernel
theorem k_sU16k39f1 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 39 12 1 = true := by decide +kernel
theorem k_sU16k39f2 : scalarRunHit 16 1 50 (expand M.w2) M.zU16 39 12 2 = true := by decide +kernel
#print axioms k_sU16k39f2

end Alias29.PairLite.Tape.P2Kernel.M.MediumStepU16ProtoKernel
