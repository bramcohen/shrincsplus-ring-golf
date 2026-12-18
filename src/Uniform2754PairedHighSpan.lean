import Uniform2754PairedHighKernel
namespace Alias29.PairLite.Tape.P2Kernel
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 700000
theorem hit1f0 : (List.range 2).all (fun t => decide (g10 0 (1+t) = read z10 0 (1+t))) = true := by decide +kernel
#print axioms hit1f0
theorem hit1f1 : (List.range 2).all (fun t => decide (g10 1 (1+t) = read z10 1 (1+t))) = true := by decide +kernel
#print axioms hit1f1
theorem hit1f2 : (List.range 2).all (fun t => decide (g10 2 (1+t) = read z10 2 (1+t))) = true := by decide +kernel
#print axioms hit1f2
end Alias29.PairLite.Tape.P2Kernel
