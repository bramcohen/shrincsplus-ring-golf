import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B8Q17
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def r0 : Row := warmRow 16 8 17 0
def r1 : Row := warmRow 16 8 17 1
def r2 : Row := warmRow 16 8 17 2
def r3 : Row := warmRow 16 8 17 3
def r4 : Row := warmRow 16 8 17 4
def r5 : Row := warmRow 16 8 17 5
def r6 : Row := warmRow 16 8 17 6
def r7 : Row := warmRow 16 8 17 7
def r8 : Row := warmRow 16 8 17 8
def r9 : Row := warmRow 16 8 17 9
def r10 : Row := warmRow 16 8 17 10
def r11 : Row := warmRow 16 8 17 11
def r12 : Row := warmRow 16 8 17 12
def r13 : Row := warmRow 16 8 17 13
def r14 : Row := warmRow 16 8 17 14
def r15 : Row := warmRow 16 8 17 15
def r16 : Row := warmRow 16 8 17 16
def r17 : Row := warmRow 16 8 17 17
def sheet : Sheet := (put 17 r17 (put 16 r16 (put 15 r15 (put 14 r14 (put 13 r13 (put 12 r12 (put 11 r11 (put 10 r10 (put 9 r9 (put 8 r8 (put 7 r7 (put 6 r6 (put 5 r5 (put 4 r4 (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0)))))))))))))))))))
