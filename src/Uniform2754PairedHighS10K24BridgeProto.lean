import Uniform2754PairedHighS10K24Proto
import Uniform2754PairedHighSlabSoundProto

/-! Certified bridge from `Uniform2754PairedHighS10K24Proto` to the exact 9 theorem statements of `Uniform2754PairedHighS10K24.lean`. -/
namespace Alias29.PairLite.Tape.P2Kernel.S10K24Proto
open Alias29.PairLite.Tape.P2Kernel

theorem s10k24f0 : runHit segmentG z10 24 7 0 = true := runHit_of_scalarRunHit rfl S10K24ProtoKernel.k_s10k24f0
theorem s10k24f1 : runHit segmentG z10 24 7 1 = true := runHit_of_scalarRunHit rfl S10K24ProtoKernel.k_s10k24f1
theorem s10k24f2 : runHit segmentG z10 24 7 2 = true := runHit_of_scalarRunHit rfl S10K24ProtoKernel.k_s10k24f2
theorem s10k31f0 : runHit segmentG z10 31 7 0 = true := runHit_of_scalarRunHit rfl S10K24ProtoKernel.k_s10k31f0
theorem s10k31f1 : runHit segmentG z10 31 7 1 = true := runHit_of_scalarRunHit rfl S10K24ProtoKernel.k_s10k31f1
theorem s10k31f2 : runHit segmentG z10 31 7 2 = true := runHit_of_scalarRunHit rfl S10K24ProtoKernel.k_s10k31f2
theorem s10k38f0 : runHit segmentG z10 38 7 0 = true := runHit_of_scalarRunHit rfl S10K24ProtoKernel.k_s10k38f0
theorem s10k38f1 : runHit segmentG z10 38 7 1 = true := runHit_of_scalarRunHit rfl S10K24ProtoKernel.k_s10k38f1
theorem s10k38f2 : runHit segmentG z10 38 7 2 = true := runHit_of_scalarRunHit rfl S10K24ProtoKernel.k_s10k38f2

#print axioms s10k24f0
#print axioms s10k38f2

end Alias29.PairLite.Tape.P2Kernel.S10K24Proto
