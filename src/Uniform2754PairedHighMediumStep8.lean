import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighMediumGen
namespace Alias29.PairLite.Tape.P2Kernel.M
set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000
private theorem ok {lo n f : ℕ} (h : scalarRunHit 16 8 50 (expand w9) z8 lo n f = true := by decide +kernel) : runHit stage8 z8 lo n f = true := runHit_of_scalarRunHit rfl h
theorem s8k0f0 : runHit stage8 z8 0 8 0 = true := ok
theorem s8k0f1 : runHit stage8 z8 0 8 1 = true := ok
theorem s8k0f2 : runHit stage8 z8 0 8 2 = true := ok
theorem s8k8f0 : runHit stage8 z8 8 8 0 = true := ok
theorem s8k8f1 : runHit stage8 z8 8 8 1 = true := ok
theorem s8k8f2 : runHit stage8 z8 8 8 2 = true := ok
theorem s8k16f0 : runHit stage8 z8 16 11 0 = true := ok
theorem s8k16f1 : runHit stage8 z8 16 11 1 = true := ok
theorem s8k16f2 : runHit stage8 z8 16 11 2 = true := ok
theorem s8k27f0 : runHit stage8 z8 27 12 0 = true := ok
theorem s8k27f1 : runHit stage8 z8 27 12 1 = true := ok
theorem s8k27f2 : runHit stage8 z8 27 12 2 = true := ok
theorem s8k39f0 : runHit stage8 z8 39 12 0 = true := ok
theorem s8k39f1 : runHit stage8 z8 39 12 1 = true := ok
theorem s8k39f2 : runHit stage8 z8 39 12 2 = true := ok
#print axioms s8k39f2
end Alias29.PairLite.Tape.P2Kernel.M
