import ExactMaskStage7B2X2752
namespace Alias29.PairLite.Tape.P1.TrialSeven
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxRecDepth 96000
set_option maxHeartbeats 650000000
set_option exponentiation.threshold 1200000
set_option Elab.async false

theorem cap16 : opening 16 7 8 after2 ≤ 40926278667237361655 * 16^7 := by decide +kernel
#print axioms cap16
theorem cap32 : opening 32 7 8 after2 ≤ 9868594418877929369 * 32^7 := by decide +kernel
#print axioms cap32
theorem cap64 : opening 64 7 8 after2 ≤ 2754030940138199445 * 64^7 := by decide +kernel
#print axioms cap64
end Alias29.PairLite.Tape.P1.TrialSeven

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.TrialSeven

theorem replay7 : ReplayBound 7 := by
  refine ⟨8, after2, chainPlan, below2, ?_⟩
  intro k
  fin_cases k
  · exact cap16
  · exact cap32
  · exact cap64
#print axioms replay7
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
