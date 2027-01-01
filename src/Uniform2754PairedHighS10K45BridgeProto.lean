import Uniform2754PairedHighS10K45Proto
import Uniform2754PairedHighSlabSoundProto

/-! Certified bridge from `Uniform2754PairedHighS10K45Proto` to the exact 9 theorem statements of `Uniform2754PairedHighS10K45.lean`. -/
namespace Alias29.PairLite.Tape.P2Kernel.S10K45Proto
open Alias29.PairLite.Tape.P2Kernel

theorem s10k45f0 : runHit segmentG z10 45 10 0 = true := runHit_of_scalarRunHit rfl S10K45ProtoKernel.k_s10k45f0
theorem s10k45f1 : runHit segmentG z10 45 10 1 = true := runHit_of_scalarRunHit rfl S10K45ProtoKernel.k_s10k45f1
theorem s10k45f2 : runHit segmentG z10 45 10 2 = true := runHit_of_scalarRunHit rfl S10K45ProtoKernel.k_s10k45f2
theorem s10k55f0 : runHit segmentG z10 55 10 0 = true := runHit_of_scalarRunHit rfl S10K45ProtoKernel.k_s10k55f0
theorem s10k55f1 : runHit segmentG z10 55 10 1 = true := runHit_of_scalarRunHit rfl S10K45ProtoKernel.k_s10k55f1
theorem s10k55f2 : runHit segmentG z10 55 10 2 = true := runHit_of_scalarRunHit rfl S10K45ProtoKernel.k_s10k55f2
theorem s10k65f0 : runHit segmentG z10 65 9 0 = true := runHit_of_scalarRunHit rfl S10K45ProtoKernel.k_s10k65f0
theorem s10k65f1 : runHit segmentG z10 65 9 1 = true := runHit_of_scalarRunHit rfl S10K45ProtoKernel.k_s10k65f1
theorem s10k65f2 : runHit segmentG z10 65 9 2 = true := runHit_of_scalarRunHit rfl S10K45ProtoKernel.k_s10k65f2

#print axioms s10k45f0
#print axioms s10k65f2

end Alias29.PairLite.Tape.P2Kernel.S10K45Proto
