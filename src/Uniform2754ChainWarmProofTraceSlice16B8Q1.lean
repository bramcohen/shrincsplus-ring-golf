import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B8Q1
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def r0 : Row := warmRow 16 8 1 0
def r1 : Row := warmRow 16 8 1 1
def sheet : Sheet := (put 1 r1 (put 0 r0 (fun _ _ => 0)))
