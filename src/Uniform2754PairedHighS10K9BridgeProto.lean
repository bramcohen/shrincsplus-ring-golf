import Uniform2754PairedHighS10K9Proto
import Uniform2754PairedHighSlabSoundProto

/-! Certified bridge from `Uniform2754PairedHighS10K9Proto` to the exact 9 theorem statements of `Uniform2754PairedHighS10K9.lean`. -/
namespace Alias29.PairLite.Tape.P2Kernel.S10K9Proto
open Alias29.PairLite.Tape.P2Kernel

theorem s10k9f0 : runHit segmentG z10 9 5 0 = true := runHit_of_scalarRunHit rfl S10K9ProtoKernel.k_s10k9f0
theorem s10k9f1 : runHit segmentG z10 9 5 1 = true := runHit_of_scalarRunHit rfl S10K9ProtoKernel.k_s10k9f1
theorem s10k9f2 : runHit segmentG z10 9 5 2 = true := runHit_of_scalarRunHit rfl S10K9ProtoKernel.k_s10k9f2
theorem s10k14f0 : runHit segmentG z10 14 5 0 = true := runHit_of_scalarRunHit rfl S10K9ProtoKernel.k_s10k14f0
theorem s10k14f1 : runHit segmentG z10 14 5 1 = true := runHit_of_scalarRunHit rfl S10K9ProtoKernel.k_s10k14f1
theorem s10k14f2 : runHit segmentG z10 14 5 2 = true := runHit_of_scalarRunHit rfl S10K9ProtoKernel.k_s10k14f2
theorem s10k19f0 : runHit segmentG z10 19 5 0 = true := runHit_of_scalarRunHit rfl S10K9ProtoKernel.k_s10k19f0
theorem s10k19f1 : runHit segmentG z10 19 5 1 = true := runHit_of_scalarRunHit rfl S10K9ProtoKernel.k_s10k19f1
theorem s10k19f2 : runHit segmentG z10 19 5 2 = true := runHit_of_scalarRunHit rfl S10K9ProtoKernel.k_s10k19f2

#print axioms s10k9f0
#print axioms s10k19f2

end Alias29.PairLite.Tape.P2Kernel.S10K9Proto
