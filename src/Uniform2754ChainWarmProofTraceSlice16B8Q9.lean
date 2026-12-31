import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B8Q9
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def r0 : Row := warmRow 16 8 9 0
def r1 : Row := warmRow 16 8 9 1
def r2 : Row := warmRow 16 8 9 2
def r3 : Row := warmRow 16 8 9 3
def r4 : Row := warmRow 16 8 9 4
def r5 : Row := warmRow 16 8 9 5
def r6 : Row := warmRow 16 8 9 6
def r7 : Row := warmRow 16 8 9 7
def r8 : Row := warmRow 16 8 9 8
def r9 : Row := warmRow 16 8 9 9
def sheet : Sheet := (put 9 r9 (put 8 r8 (put 7 r7 (put 6 r6 (put 5 r5 (put 4 r4 (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0)))))))))))
