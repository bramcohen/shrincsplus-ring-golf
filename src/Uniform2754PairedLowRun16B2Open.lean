import Uniform2754PairedLowRun16B2
namespace Alias29.PairLite.Tape.P1.Compact.Run16B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 16 8 result ≤ 58345376451157988919965 * 16^16 := by decide +kernel
theorem at32 : opening 32 16 8 result ≤ 12455723357203078651957 * 32^16 := by decide +kernel
theorem at64 : opening 64 16 8 result ≤ 3231391510780730857945 * 64^16 := by decide +kernel
end Alias29.PairLite.Tape.P1.Compact.Run16B2
