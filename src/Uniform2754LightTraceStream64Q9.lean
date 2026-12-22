import Uniform2754LightTraceSaved
import Uniform2754ChainWarmProofTraceStream64Q9S5

/-! UNTESTED. The trace rows of the public stream `Stream64Q9` (width 64, `q = 9`), from its seven saved states `h0 .. h6`
(`h0` and `h1` in `S0`, `h2` to `h6` in `S1` to `S5`). `rows64Q9` has `seen = pick7 w0 .. w6` and `debt = pick7 d0 .. d6`.
No new computation: only the existing saved theorems are used. No `sorry`. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light WarmCore.Intake.Light.Stream.Stream64Q9

def rows64Q9 : TraceRows s :=
  TraceRows.ofSeven w0 w1 w2 w3 w4 w5 w6 d0 d1 d2 d3 d4 d5 d6 h0 h1 h2 h3 h4 h5 h6

#print axioms rows64Q9
end Uniform2754.LightNumericBill
