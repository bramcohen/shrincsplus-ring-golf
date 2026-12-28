import LateDirectFrames10

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N10
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem d32_0 : Pass (Span.scan Span.terminalLevels 10 32 (u8 0)) 8 := .add .first (by decide +kernel)
theorem d32 : Pass (Span.scan Span.terminalLevels 10 32 (u8 0)) 11 := .add d32_0 (by decide +kernel)

theorem d33_0 : Pass (Span.scan Span.terminalLevels 10 33 (u8 1)) 8 := .add .first (by decide +kernel)
theorem d33 : Pass (Span.scan Span.terminalLevels 10 33 (u8 1)) 11 := .add d33_0 (by decide +kernel)

theorem d34_0 : Pass (Span.scan Span.terminalLevels 10 34 (u8 2)) 8 := .add .first (by decide +kernel)
theorem d34 : Pass (Span.scan Span.terminalLevels 10 34 (u8 2)) 11 := .add d34_0 (by decide +kernel)

theorem d35_0 : Pass (Span.scan Span.terminalLevels 10 35 (u8 3)) 8 := .add .first (by decide +kernel)
theorem d35 : Pass (Span.scan Span.terminalLevels 10 35 (u8 3)) 11 := .add d35_0 (by decide +kernel)

theorem d36_0 : Pass (Span.scan Span.terminalLevels 10 36 (u9 0)) 8 := .add .first (by decide +kernel)
theorem d36 : Pass (Span.scan Span.terminalLevels 10 36 (u9 0)) 11 := .add d36_0 (by decide +kernel)

theorem d37_0 : Pass (Span.scan Span.terminalLevels 10 37 (u9 1)) 8 := .add .first (by decide +kernel)
theorem d37 : Pass (Span.scan Span.terminalLevels 10 37 (u9 1)) 11 := .add d37_0 (by decide +kernel)

theorem d38_0 : Pass (Span.scan Span.terminalLevels 10 38 (u9 2)) 8 := .add .first (by decide +kernel)
theorem d38 : Pass (Span.scan Span.terminalLevels 10 38 (u9 2)) 11 := .add d38_0 (by decide +kernel)

theorem d39_0 : Pass (Span.scan Span.terminalLevels 10 39 (u9 3)) 8 := .add .first (by decide +kernel)
theorem d39 : Pass (Span.scan Span.terminalLevels 10 39 (u9 3)) 11 := .add d39_0 (by decide +kernel)

theorem d40_0 : Pass (Span.scan Span.terminalLevels 10 40 (u10 0)) 8 := .add .first (by decide +kernel)
theorem d40 : Pass (Span.scan Span.terminalLevels 10 40 (u10 0)) 11 := .add d40_0 (by decide +kernel)

theorem d41_0 : Pass (Span.scan Span.terminalLevels 10 41 (u10 1)) 8 := .add .first (by decide +kernel)
theorem d41 : Pass (Span.scan Span.terminalLevels 10 41 (u10 1)) 11 := .add d41_0 (by decide +kernel)

theorem d42_0 : Pass (Span.scan Span.terminalLevels 10 42 (u10 2)) 8 := .add .first (by decide +kernel)
theorem d42 : Pass (Span.scan Span.terminalLevels 10 42 (u10 2)) 11 := .add d42_0 (by decide +kernel)

theorem d43_0 : Pass (Span.scan Span.terminalLevels 10 43 (u10 3)) 8 := .add .first (by decide +kernel)
theorem d43 : Pass (Span.scan Span.terminalLevels 10 43 (u10 3)) 11 := .add d43_0 (by decide +kernel)


end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N10
