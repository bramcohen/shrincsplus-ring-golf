import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B8Q8
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def r0 : Row := warmRow 16 8 8 0
def r1 : Row := warmRow 16 8 8 1
def r2 : Row := warmRow 16 8 8 2
def r3 : Row := warmRow 16 8 8 3
def r4 : Row := warmRow 16 8 8 4
def r5 : Row := warmRow 16 8 8 5
def r6 : Row := warmRow 16 8 8 6
def r7 : Row := warmRow 16 8 8 7
def r8 : Row := warmRow 16 8 8 8
def sheet : Sheet := (put 8 r8 (put 7 r7 (put 6 r6 (put 5 r5 (put 4 r4 (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0))))))))))
