import Uniform2754PairedHighMediumStep9Proto
import Uniform2754PairedHighSlabSoundProto

/-!
Certified bridge from `Uniform2754PairedHighMediumStep9Proto` (`scalarRunHit`)
to the exact 15 theorem statements `runHit stage9 z9 lo n f = true` of
`Uniform2754PairedHighMediumStep9.lean`.
-/

namespace Alias29.PairLite.Tape.P2Kernel.M.Proto
open Alias29.PairLite.Tape.P2Kernel

theorem s9k0f0 : runHit M.stage9 M.z9 0 8 0 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k0f0
theorem s9k0f1 : runHit M.stage9 M.z9 0 8 1 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k0f1
theorem s9k0f2 : runHit M.stage9 M.z9 0 8 2 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k0f2
theorem s9k8f0 : runHit M.stage9 M.z9 8 8 0 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k8f0
theorem s9k8f1 : runHit M.stage9 M.z9 8 8 1 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k8f1
theorem s9k8f2 : runHit M.stage9 M.z9 8 8 2 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k8f2
theorem s9k16f0 : runHit M.stage9 M.z9 16 11 0 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k16f0
theorem s9k16f1 : runHit M.stage9 M.z9 16 11 1 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k16f1
theorem s9k16f2 : runHit M.stage9 M.z9 16 11 2 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k16f2
theorem s9k27f0 : runHit M.stage9 M.z9 27 12 0 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k27f0
theorem s9k27f1 : runHit M.stage9 M.z9 27 12 1 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k27f1
theorem s9k27f2 : runHit M.stage9 M.z9 27 12 2 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k27f2
theorem s9k39f0 : runHit M.stage9 M.z9 39 12 0 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k39f0
theorem s9k39f1 : runHit M.stage9 M.z9 39 12 1 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k39f1
theorem s9k39f2 : runHit M.stage9 M.z9 39 12 2 = true := runHit_of_scalarRunHit rfl ProtoKernel.k_s9k39f2

#print axioms s9k0f0
#print axioms s9k39f2

end Alias29.PairLite.Tape.P2Kernel.M.Proto
