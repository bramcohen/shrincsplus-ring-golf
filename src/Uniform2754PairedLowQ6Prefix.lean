import Uniform2754PairedLowQ6PrefixBound16Check2752
import Uniform2754PairedLowQ6PrefixBound32Check2752
import Uniform2754PairedLowQ6PrefixBound64Check2752
namespace Alias29.PairLite.Tape.P1.Q6M6
set_option maxHeartbeats 155000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 450000
theorem p16 : entry6 16 ≤ 11375328216742470748 * 16^6 := bound16
theorem p32 : entry6 32 ≤ 2746709527859122930 * 32^6 := bound32
theorem p64 : entry6 64 ≤ 770693068951392982 * 64^6 := bound64
#print axioms p16
#print axioms p32
#print axioms p64
end Alias29.PairLite.Tape.P1.Q6M6
