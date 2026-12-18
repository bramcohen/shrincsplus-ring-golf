import Uniform2754PairedLowRun10B2
namespace Alias29.PairLite.Tape.P1.Compact.Run10B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 10 8 result ≤ 798928108565505094816 * 16^10 := by decide +kernel
theorem at32 : opening 32 10 8 result ≤ 183674002159383198847 * 32^10 := by decide +kernel
theorem at64 : opening 64 10 8 result ≤ 49395776325706295306 * 64^10 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run10B2
