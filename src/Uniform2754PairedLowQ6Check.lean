import Uniform2754PairedLowQ6M6
namespace Alias29.PairLite.Tape.P1.Q6M6
set_option maxHeartbeats 155000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 450000
theorem checked : test base cols 0 9 = true := by decide +kernel
#print axioms checked
end Alias29.PairLite.Tape.P1.Q6M6
