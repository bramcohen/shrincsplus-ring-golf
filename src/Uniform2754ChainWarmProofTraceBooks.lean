import Uniform2754ChainWarmProofTraceGenerate

/-! The nine books consumed by TraceQuote and TraceLink. Each is computed from
Alias29Alphabet during elaboration; no external table files are needed. -/
namespace WarmCore
set_option maxHeartbeats 10000000

def book16_1_0 : Book := Generate.bookOfList (eval% Generate.generateBookList 16 1 0)
def book16_1_2 : Book := Generate.bookOfList (eval% Generate.generateBookList 16 1 2)
def book32_1_0 : Book := Generate.bookOfList (eval% Generate.generateBookList 32 1 0)
def book32_1_2 : Book := Generate.bookOfList (eval% Generate.generateBookList 32 1 2)
def book64_1_0 : Book := Generate.bookOfList (eval% Generate.generateBookList 64 1 0)
def book64_1_2 : Book := Generate.bookOfList (eval% Generate.generateBookList 64 1 2)
def book16_7_0 : Book := Generate.bookOfList (eval% Generate.generateBookList 16 7 0)
def book16_7_2 : Book := Generate.bookOfList (eval% Generate.generateBookList 16 7 2)
def book16_8_1 : Book := Generate.bookOfList (eval% Generate.generateBookList 16 8 1)

end WarmCore
