import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighGen
namespace Alias29.PairLite.Tape.P2Kernel
set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000
private theorem ok {lo n f : ℕ} (h : scalarRunHit 16 4 73 (expand w5) z4 lo n f = true := by decide +kernel) : runHit stage4 z4 lo n f = true := runHit_of_scalarRunHit rfl h
theorem s4k0f0 : runHit stage4 z4 0 6 0 = true := ok
theorem s4k0f1 : runHit stage4 z4 0 6 1 = true := ok
theorem s4k0f2 : runHit stage4 z4 0 6 2 = true := ok
theorem s4k6f0 : runHit stage4 z4 6 6 0 = true := ok
theorem s4k6f1 : runHit stage4 z4 6 6 1 = true := ok
theorem s4k6f2 : runHit stage4 z4 6 6 2 = true := ok
theorem s4k12f0 : runHit stage4 z4 12 6 0 = true := ok
theorem s4k12f1 : runHit stage4 z4 12 6 1 = true := ok
theorem s4k12f2 : runHit stage4 z4 12 6 2 = true := ok
theorem s4k18f0 : runHit stage4 z4 18 6 0 = true := ok
theorem s4k18f1 : runHit stage4 z4 18 6 1 = true := ok
theorem s4k18f2 : runHit stage4 z4 18 6 2 = true := ok
theorem s4k24f0 : runHit stage4 z4 24 9 0 = true := ok
theorem s4k24f1 : runHit stage4 z4 24 9 1 = true := ok
theorem s4k24f2 : runHit stage4 z4 24 9 2 = true := ok
theorem s4k33f0 : runHit stage4 z4 33 9 0 = true := ok
theorem s4k33f1 : runHit stage4 z4 33 9 1 = true := ok
theorem s4k33f2 : runHit stage4 z4 33 9 2 = true := ok
theorem s4k42f0 : runHit stage4 z4 42 14 0 = true := ok
theorem s4k42f1 : runHit stage4 z4 42 14 1 = true := ok
theorem s4k42f2 : runHit stage4 z4 42 14 2 = true := ok
theorem s4k56f0 : runHit stage4 z4 56 18 0 = true := ok
theorem s4k56f1 : runHit stage4 z4 56 18 1 = true := ok
theorem s4k56f2 : runHit stage4 z4 56 18 2 = true := ok
#print axioms s4k56f2
end Alias29.PairLite.Tape.P2Kernel
