import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighMediumGen
namespace Alias29.PairLite.Tape.P2Kernel.M
set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000
private theorem ok {lo n f : ℕ} (h : scalarRunHit 16 6 50 (expand w7) z6 lo n f = true := by decide +kernel) : runHit stage6 z6 lo n f = true := runHit_of_scalarRunHit rfl h
theorem s6k0f0 : runHit stage6 z6 0 8 0 = true := ok
theorem s6k0f1 : runHit stage6 z6 0 8 1 = true := ok
theorem s6k0f2 : runHit stage6 z6 0 8 2 = true := ok
theorem s6k8f0 : runHit stage6 z6 8 8 0 = true := ok
theorem s6k8f1 : runHit stage6 z6 8 8 1 = true := ok
theorem s6k8f2 : runHit stage6 z6 8 8 2 = true := ok
theorem s6k16f0 : runHit stage6 z6 16 11 0 = true := ok
theorem s6k16f1 : runHit stage6 z6 16 11 1 = true := ok
theorem s6k16f2 : runHit stage6 z6 16 11 2 = true := ok
theorem s6k27f0 : runHit stage6 z6 27 12 0 = true := ok
theorem s6k27f1 : runHit stage6 z6 27 12 1 = true := ok
theorem s6k27f2 : runHit stage6 z6 27 12 2 = true := ok
theorem s6k39f0 : runHit stage6 z6 39 12 0 = true := ok
theorem s6k39f1 : runHit stage6 z6 39 12 1 = true := ok
theorem s6k39f2 : runHit stage6 z6 39 12 2 = true := ok
#print axioms s6k39f2
end Alias29.PairLite.Tape.P2Kernel.M
