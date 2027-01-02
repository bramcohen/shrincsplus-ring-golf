import LateDirectFrames17

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N17
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

private abbrev P0 := Pass (Span.scan Span.terminalLevels 17 32 (u8 0))
theorem d32_0 : P0 8 := .add .first (by decide +kernel)
theorem d32_1 : P0 16 := .add d32_0 (by decide +kernel)
theorem d32 : P0 18 := .add d32_1 (by decide +kernel)

private abbrev P1 := Pass (Span.scan Span.terminalLevels 17 33 (u8 1))
theorem d33_0 : P1 8 := .add .first (by decide +kernel)
theorem d33_1 : P1 16 := .add d33_0 (by decide +kernel)
theorem d33 : P1 18 := .add d33_1 (by decide +kernel)

private abbrev P2 := Pass (Span.scan Span.terminalLevels 17 34 (u8 2))
theorem d34_0 : P2 8 := .add .first (by decide +kernel)
theorem d34_1 : P2 16 := .add d34_0 (by decide +kernel)
theorem d34 : P2 18 := .add d34_1 (by decide +kernel)

private abbrev P3 := Pass (Span.scan Span.terminalLevels 17 35 (u8 3))
theorem d35_0 : P3 8 := .add .first (by decide +kernel)
theorem d35_1 : P3 16 := .add d35_0 (by decide +kernel)
theorem d35 : P3 18 := .add d35_1 (by decide +kernel)

private abbrev P4 := Pass (Span.scan Span.terminalLevels 17 36 (u9 0))
theorem d36_0 : P4 8 := .add .first (by decide +kernel)
theorem d36_1 : P4 16 := .add d36_0 (by decide +kernel)
theorem d36 : P4 18 := .add d36_1 (by decide +kernel)

private abbrev P5 := Pass (Span.scan Span.terminalLevels 17 37 (u9 1))
theorem d37_0 : P5 8 := .add .first (by decide +kernel)
theorem d37_1 : P5 16 := .add d37_0 (by decide +kernel)
theorem d37 : P5 18 := .add d37_1 (by decide +kernel)

private abbrev P6 := Pass (Span.scan Span.terminalLevels 17 38 (u9 2))
theorem d38_0 : P6 8 := .add .first (by decide +kernel)
theorem d38_1 : P6 16 := .add d38_0 (by decide +kernel)
theorem d38 : P6 18 := .add d38_1 (by decide +kernel)

private abbrev P7 := Pass (Span.scan Span.terminalLevels 17 39 (u9 3))
theorem d39_0 : P7 8 := .add .first (by decide +kernel)
theorem d39_1 : P7 16 := .add d39_0 (by decide +kernel)
theorem d39 : P7 18 := .add d39_1 (by decide +kernel)

private abbrev P8 := Pass (Span.scan Span.terminalLevels 17 40 (u10 0))
theorem d40_0 : P8 8 := .add .first (by decide +kernel)
theorem d40_1 : P8 16 := .add d40_0 (by decide +kernel)
theorem d40 : P8 18 := .add d40_1 (by decide +kernel)

private abbrev P9 := Pass (Span.scan Span.terminalLevels 17 41 (u10 1))
theorem d41_0 : P9 8 := .add .first (by decide +kernel)
theorem d41_1 : P9 16 := .add d41_0 (by decide +kernel)
theorem d41 : P9 18 := .add d41_1 (by decide +kernel)

private abbrev P10 := Pass (Span.scan Span.terminalLevels 17 42 (u10 2))
theorem d42_0 : P10 8 := .add .first (by decide +kernel)
theorem d42_1 : P10 16 := .add d42_0 (by decide +kernel)
theorem d42 : P10 18 := .add d42_1 (by decide +kernel)

private abbrev P11 := Pass (Span.scan Span.terminalLevels 17 43 (u10 3))
theorem d43_0 : P11 8 := .add .first (by decide +kernel)
theorem d43_1 : P11 16 := .add d43_0 (by decide +kernel)
theorem d43 : P11 18 := .add d43_1 (by decide +kernel)


end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N17
