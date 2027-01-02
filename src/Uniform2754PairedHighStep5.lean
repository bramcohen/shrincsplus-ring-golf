import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighGen
namespace Alias29.PairLite.Tape.P2Kernel
set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000
private theorem ok {lo n f : ℕ} (h : scalarRunHit 16 5 73 (expand w6) z5 lo n f = true := by decide +kernel) : runHit stage5 z5 lo n f = true := runHit_of_scalarRunHit rfl h
theorem s5k0f0 : runHit stage5 z5 0 6 0 = true := ok
theorem s5k0f1 : runHit stage5 z5 0 6 1 = true := ok
theorem s5k0f2 : runHit stage5 z5 0 6 2 = true := ok
theorem s5k6f0 : runHit stage5 z5 6 6 0 = true := ok
theorem s5k6f1 : runHit stage5 z5 6 6 1 = true := ok
theorem s5k6f2 : runHit stage5 z5 6 6 2 = true := ok
theorem s5k12f0 : runHit stage5 z5 12 6 0 = true := ok
theorem s5k12f1 : runHit stage5 z5 12 6 1 = true := ok
theorem s5k12f2 : runHit stage5 z5 12 6 2 = true := ok
theorem s5k18f0 : runHit stage5 z5 18 6 0 = true := ok
theorem s5k18f1 : runHit stage5 z5 18 6 1 = true := ok
theorem s5k18f2 : runHit stage5 z5 18 6 2 = true := ok
theorem s5k24f0 : runHit stage5 z5 24 9 0 = true := ok
theorem s5k24f1 : runHit stage5 z5 24 9 1 = true := ok
theorem s5k24f2 : runHit stage5 z5 24 9 2 = true := ok
theorem s5k33f0 : runHit stage5 z5 33 9 0 = true := ok
theorem s5k33f1 : runHit stage5 z5 33 9 1 = true := ok
theorem s5k33f2 : runHit stage5 z5 33 9 2 = true := ok
theorem s5k42f0 : runHit stage5 z5 42 14 0 = true := ok
theorem s5k42f1 : runHit stage5 z5 42 14 1 = true := ok
theorem s5k42f2 : runHit stage5 z5 42 14 2 = true := ok
theorem s5k56f0 : runHit stage5 z5 56 18 0 = true := ok
theorem s5k56f1 : runHit stage5 z5 56 18 1 = true := ok
theorem s5k56f2 : runHit stage5 z5 56 18 2 = true := ok
#print axioms s5k56f2
end Alias29.PairLite.Tape.P2Kernel
