import LateDirectFrames7

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N7
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem d32 : Pass (Span.scan Span.terminalLevels 7 32 (u8 0)) 8 := .add .first (by decide +kernel)

theorem d33 : Pass (Span.scan Span.terminalLevels 7 33 (u8 1)) 8 := .add .first (by decide +kernel)

theorem d34 : Pass (Span.scan Span.terminalLevels 7 34 (u8 2)) 8 := .add .first (by decide +kernel)

theorem d35 : Pass (Span.scan Span.terminalLevels 7 35 (u8 3)) 8 := .add .first (by decide +kernel)

theorem d36 : Pass (Span.scan Span.terminalLevels 7 36 (u9 0)) 8 := .add .first (by decide +kernel)

theorem d37 : Pass (Span.scan Span.terminalLevels 7 37 (u9 1)) 8 := .add .first (by decide +kernel)

theorem d38 : Pass (Span.scan Span.terminalLevels 7 38 (u9 2)) 8 := .add .first (by decide +kernel)

theorem d39 : Pass (Span.scan Span.terminalLevels 7 39 (u9 3)) 8 := .add .first (by decide +kernel)

theorem d40 : Pass (Span.scan Span.terminalLevels 7 40 (u10 0)) 8 := .add .first (by decide +kernel)

theorem d41 : Pass (Span.scan Span.terminalLevels 7 41 (u10 1)) 8 := .add .first (by decide +kernel)

theorem d42 : Pass (Span.scan Span.terminalLevels 7 42 (u10 2)) 8 := .add .first (by decide +kernel)

theorem d43 : Pass (Span.scan Span.terminalLevels 7 43 (u10 3)) 8 := .add .first (by decide +kernel)


end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N7
