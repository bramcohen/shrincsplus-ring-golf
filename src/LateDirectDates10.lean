import LateDirectFrames10

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N10
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

private abbrev D (k x : Nat) := Pass (Span.scan Span.terminalLevels 10 k x)
theorem d32 : D 32 (u8 0) 11 := .s1 11 (.s1 8 .first)
theorem d33 : D 33 (u8 1) 11 := .s1 11 (.s1 8 .first)
theorem d34 : D 34 (u8 2) 11 := .s1 11 (.s1 8 .first)
theorem d35 : D 35 (u8 3) 11 := .s1 11 (.s1 8 .first)
theorem d36 : D 36 (u9 0) 11 := .s1 11 (.s1 8 .first)
theorem d37 : D 37 (u9 1) 11 := .s1 11 (.s1 8 .first)
theorem d38 : D 38 (u9 2) 11 := .s1 11 (.s1 8 .first)
theorem d39 : D 39 (u9 3) 11 := .s1 11 (.s1 8 .first)
theorem d40 : D 40 (u10 0) 11 := .s1 11 (.s1 8 .first)
theorem d41 : D 41 (u10 1) 11 := .s1 11 (.s1 8 .first)
theorem d42 : D 42 (u10 2) 11 := .s1 11 (.s1 8 .first)
theorem d43 : D 43 (u10 3) 11 := .s1 11 (.s1 8 .first)
end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N10
