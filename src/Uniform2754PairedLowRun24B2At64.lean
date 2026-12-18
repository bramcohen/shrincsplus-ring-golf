import Uniform2754PairedLowRun24B2
namespace Alias29.PairLite.Tape.P1.Compact.Run24B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at64 : opening 64 24 8 result ≤ 194119437159585036410342 * 64^24 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.Run24B2
