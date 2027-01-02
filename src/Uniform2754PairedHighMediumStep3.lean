import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighMediumGen
namespace Alias29.PairLite.Tape.P2Kernel.M
set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000
private theorem ok {lo n f : ℕ} (h : scalarRunHit 16 3 50 (expand w4) z3 lo n f = true := by decide +kernel) : runHit stage3 z3 lo n f = true := runHit_of_scalarRunHit rfl h
theorem s3k0f0 : runHit stage3 z3 0 8 0 = true := ok
theorem s3k0f1 : runHit stage3 z3 0 8 1 = true := ok
theorem s3k0f2 : runHit stage3 z3 0 8 2 = true := ok
theorem s3k8f0 : runHit stage3 z3 8 8 0 = true := ok
theorem s3k8f1 : runHit stage3 z3 8 8 1 = true := ok
theorem s3k8f2 : runHit stage3 z3 8 8 2 = true := ok
theorem s3k16f0 : runHit stage3 z3 16 11 0 = true := ok
theorem s3k16f1 : runHit stage3 z3 16 11 1 = true := ok
theorem s3k16f2 : runHit stage3 z3 16 11 2 = true := ok
theorem s3k27f0 : runHit stage3 z3 27 12 0 = true := ok
theorem s3k27f1 : runHit stage3 z3 27 12 1 = true := ok
theorem s3k27f2 : runHit stage3 z3 27 12 2 = true := ok
theorem s3k39f0 : runHit stage3 z3 39 12 0 = true := ok
theorem s3k39f1 : runHit stage3 z3 39 12 1 = true := ok
theorem s3k39f2 : runHit stage3 z3 39 12 2 = true := ok
#print axioms s3k39f2
end Alias29.PairLite.Tape.P2Kernel.M
