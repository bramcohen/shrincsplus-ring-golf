import LateDirectFrames7

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N7
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem x16range : Pass ((tape 16).range rates 16 1 7) 8192 := .add .first (by decide +kernel)

theorem x16ok : PagePass (tape 16) rates 16 1 7 := ⟨x16range,by decide +kernel⟩
theorem b2range : Pass ((tape 16).range rates 16 2 7) 8192 := .add .first (by decide +kernel)

theorem b2ok : PagePass (tape 16) rates 16 2 7 := ⟨b2range,by decide +kernel⟩
theorem b3range : Pass ((tape 16).range rates 16 3 7) 8192 := .add .first (by decide +kernel)

theorem b3ok : PagePass (tape 16) rates 16 3 7 := ⟨b3range,by decide +kernel⟩
theorem b4range_0 : Pass ((tape 16).range rates 16 4 7) 400 := .add .first (by decide +kernel)
theorem b4range : Pass ((tape 16).range rates 16 4 7) 8192 := .add b4range_0 (by decide +kernel)

theorem b4ok : PagePass (tape 16) rates 16 4 7 := ⟨b4range,by decide +kernel⟩
theorem b5range : Pass ((tape 16).range rates 16 5 7) 8192 := .add .first (by decide +kernel)

theorem b5ok : PagePass (tape 16) rates 16 5 7 := ⟨b5range,by decide +kernel⟩
theorem b6range_0 : Pass ((tape 16).range rates 16 6 7) 400 := .add .first (by decide +kernel)
theorem b6range : Pass ((tape 16).range rates 16 6 7) 8192 := .add b6range_0 (by decide +kernel)

theorem b6ok : PagePass (tape 16) rates 16 6 7 := ⟨b6range,by decide +kernel⟩
theorem b7range : Pass ((tape 16).range rates 16 7 7) 8192 := .add .first (by decide +kernel)

theorem b7ok : PagePass (tape 16) rates 16 7 7 := ⟨b7range,by decide +kernel⟩
theorem b8range_0 : Pass ((tape 16).range rates 16 8 7) 400 := .add .first (by decide +kernel)
theorem b8range : Pass ((tape 16).range rates 16 8 7) 8192 := .add b8range_0 (by decide +kernel)

theorem b8ok : PagePass (tape 16) rates 16 8 7 := ⟨b8range,by decide +kernel⟩
theorem b9range : Pass ((tape 16).range rates 16 9 7) 8192 := .add .first (by decide +kernel)

theorem b9ok : PagePass (tape 16) rates 16 9 7 := ⟨b9range,by decide +kernel⟩
theorem b10range : Pass ((tape 16).range rates 16 10 7) 8192 := .add .first (by decide +kernel)

theorem b10ok : PagePass (tape 16) rates 16 10 7 := ⟨b10range,by decide +kernel⟩
theorem x32range : Pass ((tape 32).range rates 32 1 7) 8192 := .add .first (by decide +kernel)

theorem x32ok : PagePass (tape 32) rates 32 1 7 := ⟨x32range,by decide +kernel⟩
theorem x64range : Pass ((tape 64).range rates 64 1 7) 8192 := .add .first (by decide +kernel)

theorem x64ok : PagePass (tape 64) rates 64 1 7 := ⟨x64range,by decide +kernel⟩

end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N7
