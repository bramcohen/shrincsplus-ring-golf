import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B8Q4
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def r0 : Row := warmRow 16 8 4 0
def r1 : Row := warmRow 16 8 4 1
def r2 : Row := warmRow 16 8 4 2
def r3 : Row := warmRow 16 8 4 3
def r4 : Row := warmRow 16 8 4 4
def sheet : Sheet := (put 4 r4 (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0))))))
