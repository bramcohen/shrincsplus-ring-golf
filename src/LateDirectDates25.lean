import LateDirectFrames25

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N25
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

private abbrev P0 := D 32 (u8 0)
private abbrev D (k x : Nat) := Pass (Span.scan Span.terminalLevels 25 k x)
theorem d32 : P0 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P1 := D 33 (u8 1)
theorem d33 : P1 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P2 := D 34 (u8 2)
theorem d34 : P2 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P3 := D 35 (u8 3)
theorem d35 : P3 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P4 := D 36 (u9 0)
theorem d36 : P4 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P5 := D 37 (u9 1)
theorem d37 : P5 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P6 := D 38 (u9 2)
theorem d38 : P6 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P7 := D 39 (u9 3)
theorem d39 : P7 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P8 := D 40 (u10 0)
theorem d40 : P8 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P9 := D 41 (u10 1)
theorem d41 : P9 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P10 := D 42 (u10 2)
theorem d42 : P10 26 := .s1 26 (.s1 24 (.s2 8 .first))
private abbrev P11 := D 43 (u10 3)
theorem d43 : P11 26 := .s1 26 (.s1 24 (.s2 8 .first))
end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N25
