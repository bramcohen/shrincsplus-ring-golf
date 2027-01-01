import Uniform2754PairedHighMediumRun

set_option Elab.async false
set_option debug.skipKernelTC true
namespace Alias29.PairLite.Tape.P2Kernel.M.Carbon2MedStep9Skip
set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000
theorem s9k0f0 : runHit stage9 z9 0 8 0 = true := by decide +kernel
theorem s9k0f1 : runHit stage9 z9 0 8 1 = true := by decide +kernel
theorem s9k0f2 : runHit stage9 z9 0 8 2 = true := by decide +kernel
theorem s9k8f0 : runHit stage9 z9 8 8 0 = true := by decide +kernel
theorem s9k8f1 : runHit stage9 z9 8 8 1 = true := by decide +kernel
theorem s9k8f2 : runHit stage9 z9 8 8 2 = true := by decide +kernel
theorem s9k16f0 : runHit stage9 z9 16 11 0 = true := by decide +kernel
theorem s9k16f1 : runHit stage9 z9 16 11 1 = true := by decide +kernel
theorem s9k16f2 : runHit stage9 z9 16 11 2 = true := by decide +kernel
theorem s9k27f0 : runHit stage9 z9 27 12 0 = true := by decide +kernel
theorem s9k27f1 : runHit stage9 z9 27 12 1 = true := by decide +kernel
theorem s9k27f2 : runHit stage9 z9 27 12 2 = true := by decide +kernel
theorem s9k39f0 : runHit stage9 z9 39 12 0 = true := by decide +kernel
theorem s9k39f1 : runHit stage9 z9 39 12 1 = true := by decide +kernel
theorem s9k39f2 : runHit stage9 z9 39 12 2 = true := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.M.Carbon2MedStep9Skip
