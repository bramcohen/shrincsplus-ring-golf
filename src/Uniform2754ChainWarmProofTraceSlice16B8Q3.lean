import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B8Q3
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def r0 : Row := warmRow 16 8 3 0
def r1 : Row := warmRow 16 8 3 1
def r2 : Row := warmRow 16 8 3 2
def r3 : Row := warmRow 16 8 3 3
def sheet : Sheet := (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0)))))
