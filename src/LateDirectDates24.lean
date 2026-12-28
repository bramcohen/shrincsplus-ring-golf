import LateDirectFrames24

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N24
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem d32_0 : Pass (Span.scan Span.terminalLevels 24 32 (u8 0)) 8 := .add .first (by decide +kernel)
theorem d32_1 : Pass (Span.scan Span.terminalLevels 24 32 (u8 0)) 16 := .add d32_0 (by decide +kernel)
theorem d32_2 : Pass (Span.scan Span.terminalLevels 24 32 (u8 0)) 24 := .add d32_1 (by decide +kernel)
theorem d32 : Pass (Span.scan Span.terminalLevels 24 32 (u8 0)) 25 := .add d32_2 (by decide +kernel)

theorem d33_0 : Pass (Span.scan Span.terminalLevels 24 33 (u8 1)) 8 := .add .first (by decide +kernel)
theorem d33_1 : Pass (Span.scan Span.terminalLevels 24 33 (u8 1)) 16 := .add d33_0 (by decide +kernel)
theorem d33_2 : Pass (Span.scan Span.terminalLevels 24 33 (u8 1)) 24 := .add d33_1 (by decide +kernel)
theorem d33 : Pass (Span.scan Span.terminalLevels 24 33 (u8 1)) 25 := .add d33_2 (by decide +kernel)

theorem d34_0 : Pass (Span.scan Span.terminalLevels 24 34 (u8 2)) 8 := .add .first (by decide +kernel)
theorem d34_1 : Pass (Span.scan Span.terminalLevels 24 34 (u8 2)) 16 := .add d34_0 (by decide +kernel)
theorem d34_2 : Pass (Span.scan Span.terminalLevels 24 34 (u8 2)) 24 := .add d34_1 (by decide +kernel)
theorem d34 : Pass (Span.scan Span.terminalLevels 24 34 (u8 2)) 25 := .add d34_2 (by decide +kernel)

theorem d35_0 : Pass (Span.scan Span.terminalLevels 24 35 (u8 3)) 8 := .add .first (by decide +kernel)
theorem d35_1 : Pass (Span.scan Span.terminalLevels 24 35 (u8 3)) 16 := .add d35_0 (by decide +kernel)
theorem d35_2 : Pass (Span.scan Span.terminalLevels 24 35 (u8 3)) 24 := .add d35_1 (by decide +kernel)
theorem d35 : Pass (Span.scan Span.terminalLevels 24 35 (u8 3)) 25 := .add d35_2 (by decide +kernel)

theorem d36_0 : Pass (Span.scan Span.terminalLevels 24 36 (u9 0)) 8 := .add .first (by decide +kernel)
theorem d36_1 : Pass (Span.scan Span.terminalLevels 24 36 (u9 0)) 16 := .add d36_0 (by decide +kernel)
theorem d36_2 : Pass (Span.scan Span.terminalLevels 24 36 (u9 0)) 24 := .add d36_1 (by decide +kernel)
theorem d36 : Pass (Span.scan Span.terminalLevels 24 36 (u9 0)) 25 := .add d36_2 (by decide +kernel)

theorem d37_0 : Pass (Span.scan Span.terminalLevels 24 37 (u9 1)) 8 := .add .first (by decide +kernel)
theorem d37_1 : Pass (Span.scan Span.terminalLevels 24 37 (u9 1)) 16 := .add d37_0 (by decide +kernel)
theorem d37_2 : Pass (Span.scan Span.terminalLevels 24 37 (u9 1)) 24 := .add d37_1 (by decide +kernel)
theorem d37 : Pass (Span.scan Span.terminalLevels 24 37 (u9 1)) 25 := .add d37_2 (by decide +kernel)

theorem d38_0 : Pass (Span.scan Span.terminalLevels 24 38 (u9 2)) 8 := .add .first (by decide +kernel)
theorem d38_1 : Pass (Span.scan Span.terminalLevels 24 38 (u9 2)) 16 := .add d38_0 (by decide +kernel)
theorem d38_2 : Pass (Span.scan Span.terminalLevels 24 38 (u9 2)) 24 := .add d38_1 (by decide +kernel)
theorem d38 : Pass (Span.scan Span.terminalLevels 24 38 (u9 2)) 25 := .add d38_2 (by decide +kernel)

theorem d39_0 : Pass (Span.scan Span.terminalLevels 24 39 (u9 3)) 8 := .add .first (by decide +kernel)
theorem d39_1 : Pass (Span.scan Span.terminalLevels 24 39 (u9 3)) 16 := .add d39_0 (by decide +kernel)
theorem d39_2 : Pass (Span.scan Span.terminalLevels 24 39 (u9 3)) 24 := .add d39_1 (by decide +kernel)
theorem d39 : Pass (Span.scan Span.terminalLevels 24 39 (u9 3)) 25 := .add d39_2 (by decide +kernel)

theorem d40_0 : Pass (Span.scan Span.terminalLevels 24 40 (u10 0)) 8 := .add .first (by decide +kernel)
theorem d40_1 : Pass (Span.scan Span.terminalLevels 24 40 (u10 0)) 16 := .add d40_0 (by decide +kernel)
theorem d40_2 : Pass (Span.scan Span.terminalLevels 24 40 (u10 0)) 24 := .add d40_1 (by decide +kernel)
theorem d40 : Pass (Span.scan Span.terminalLevels 24 40 (u10 0)) 25 := .add d40_2 (by decide +kernel)

theorem d41_0 : Pass (Span.scan Span.terminalLevels 24 41 (u10 1)) 8 := .add .first (by decide +kernel)
theorem d41_1 : Pass (Span.scan Span.terminalLevels 24 41 (u10 1)) 16 := .add d41_0 (by decide +kernel)
theorem d41_2 : Pass (Span.scan Span.terminalLevels 24 41 (u10 1)) 24 := .add d41_1 (by decide +kernel)
theorem d41 : Pass (Span.scan Span.terminalLevels 24 41 (u10 1)) 25 := .add d41_2 (by decide +kernel)

theorem d42_0 : Pass (Span.scan Span.terminalLevels 24 42 (u10 2)) 8 := .add .first (by decide +kernel)
theorem d42_1 : Pass (Span.scan Span.terminalLevels 24 42 (u10 2)) 16 := .add d42_0 (by decide +kernel)
theorem d42_2 : Pass (Span.scan Span.terminalLevels 24 42 (u10 2)) 24 := .add d42_1 (by decide +kernel)
theorem d42 : Pass (Span.scan Span.terminalLevels 24 42 (u10 2)) 25 := .add d42_2 (by decide +kernel)

theorem d43_0 : Pass (Span.scan Span.terminalLevels 24 43 (u10 3)) 8 := .add .first (by decide +kernel)
theorem d43_1 : Pass (Span.scan Span.terminalLevels 24 43 (u10 3)) 16 := .add d43_0 (by decide +kernel)
theorem d43_2 : Pass (Span.scan Span.terminalLevels 24 43 (u10 3)) 24 := .add d43_1 (by decide +kernel)
theorem d43 : Pass (Span.scan Span.terminalLevels 24 43 (u10 3)) 25 := .add d43_2 (by decide +kernel)


end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N24
