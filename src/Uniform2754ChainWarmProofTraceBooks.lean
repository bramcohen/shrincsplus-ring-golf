import Uniform2754ChainWarmProofTraceGenerate

/-! The nine books consumed by TraceQuote and TraceLink. Each is computed from
Alias29Alphabet during elaboration; no external table files are needed. -/
namespace WarmCore
open scoped WarmCore.Generate
set_option maxHeartbeats 10000000

def book16_1_0 : Book := Generate.table (eval% (Generate.book 16 1 0)) (by decide)
def book16_1_2 : Book := Generate.table (eval% (Generate.book 16 1 2)) (by decide)
def book32_1_0 : Book := Generate.table (eval% (Generate.book 32 1 0)) (by decide)
def book32_1_2 : Book := Generate.table (eval% (Generate.book 32 1 2)) (by decide)
def book64_1_0 : Book := Generate.table (eval% (Generate.book 64 1 0)) (by decide)
def book64_1_2 : Book := Generate.table (eval% (Generate.book 64 1 2)) (by decide)
def book16_7_0 : Book := Generate.table (eval% (Generate.book 16 7 0)) (by decide)
def book16_7_2 : Book := Generate.table (eval% (Generate.book 16 7 2)) (by decide)
def book16_8_1 : Book := Generate.table (eval% (Generate.book 16 8 1)) (by decide)

end WarmCore
