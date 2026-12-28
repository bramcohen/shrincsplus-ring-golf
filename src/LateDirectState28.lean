import LateDirectFrames28

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N28
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem x16range : Pass ((tape 16).range rates 16 1 28) 8192 := .add .first (by decide +kernel)

theorem x16ok : PagePass (tape 16) rates 16 1 28 := ⟨x16range,by decide +kernel⟩
theorem b2range_0 : Pass ((tape 16).range rates 16 2 28) 300 := .add .first (by decide +kernel)
theorem b2range_1 : Pass ((tape 16).range rates 16 2 28) 600 := .add b2range_0 (by decide +kernel)
theorem b2range : Pass ((tape 16).range rates 16 2 28) 8192 := .add b2range_1 (by decide +kernel)

theorem b2ok : PagePass (tape 16) rates 16 2 28 := ⟨b2range,by decide +kernel⟩
theorem b3range_0 : Pass ((tape 16).range rates 16 3 28) 300 := .add .first (by decide +kernel)
theorem b3range : Pass ((tape 16).range rates 16 3 28) 8192 := .add b3range_0 (by decide +kernel)

theorem b3ok : PagePass (tape 16) rates 16 3 28 := ⟨b3range,by decide +kernel⟩
theorem b4range_0 : Pass ((tape 16).range rates 16 4 28) 300 := .add .first (by decide +kernel)
theorem b4range_1 : Pass ((tape 16).range rates 16 4 28) 600 := .add b4range_0 (by decide +kernel)
theorem b4range_2 : Pass ((tape 16).range rates 16 4 28) 900 := .add b4range_1 (by decide +kernel)
theorem b4range_3 : Pass ((tape 16).range rates 16 4 28) 1200 := .add b4range_2 (by decide +kernel)
theorem b4range_4 : Pass ((tape 16).range rates 16 4 28) 1500 := .add b4range_3 (by decide +kernel)
theorem b4range_5 : Pass ((tape 16).range rates 16 4 28) 1800 := .add b4range_4 (by decide +kernel)
theorem b4range_6 : Pass ((tape 16).range rates 16 4 28) 2100 := .add b4range_5 (by decide +kernel)
theorem b4range : Pass ((tape 16).range rates 16 4 28) 8192 := .add b4range_6 (by decide +kernel)

theorem b4ok : PagePass (tape 16) rates 16 4 28 := ⟨b4range,by decide +kernel⟩
theorem b5range_0 : Pass ((tape 16).range rates 16 5 28) 300 := .add .first (by decide +kernel)
theorem b5range : Pass ((tape 16).range rates 16 5 28) 8192 := .add b5range_0 (by decide +kernel)

theorem b5ok : PagePass (tape 16) rates 16 5 28 := ⟨b5range,by decide +kernel⟩
theorem b6range_0 : Pass ((tape 16).range rates 16 6 28) 300 := .add .first (by decide +kernel)
theorem b6range_1 : Pass ((tape 16).range rates 16 6 28) 600 := .add b6range_0 (by decide +kernel)
theorem b6range_2 : Pass ((tape 16).range rates 16 6 28) 900 := .add b6range_1 (by decide +kernel)
theorem b6range_3 : Pass ((tape 16).range rates 16 6 28) 1200 := .add b6range_2 (by decide +kernel)
theorem b6range_4 : Pass ((tape 16).range rates 16 6 28) 1500 := .add b6range_3 (by decide +kernel)
theorem b6range_5 : Pass ((tape 16).range rates 16 6 28) 1800 := .add b6range_4 (by decide +kernel)
theorem b6range_6 : Pass ((tape 16).range rates 16 6 28) 2100 := .add b6range_5 (by decide +kernel)
theorem b6range : Pass ((tape 16).range rates 16 6 28) 8192 := .add b6range_6 (by decide +kernel)

theorem b6ok : PagePass (tape 16) rates 16 6 28 := ⟨b6range,by decide +kernel⟩
theorem b7range_0 : Pass ((tape 16).range rates 16 7 28) 300 := .add .first (by decide +kernel)
theorem b7range : Pass ((tape 16).range rates 16 7 28) 8192 := .add b7range_0 (by decide +kernel)

theorem b7ok : PagePass (tape 16) rates 16 7 28 := ⟨b7range,by decide +kernel⟩
theorem b8range_0 : Pass ((tape 16).range rates 16 8 28) 300 := .add .first (by decide +kernel)
theorem b8range_1 : Pass ((tape 16).range rates 16 8 28) 600 := .add b8range_0 (by decide +kernel)
theorem b8range_2 : Pass ((tape 16).range rates 16 8 28) 900 := .add b8range_1 (by decide +kernel)
theorem b8range_3 : Pass ((tape 16).range rates 16 8 28) 1200 := .add b8range_2 (by decide +kernel)
theorem b8range_4 : Pass ((tape 16).range rates 16 8 28) 1500 := .add b8range_3 (by decide +kernel)
theorem b8range_5 : Pass ((tape 16).range rates 16 8 28) 1800 := .add b8range_4 (by decide +kernel)
theorem b8range_6 : Pass ((tape 16).range rates 16 8 28) 2100 := .add b8range_5 (by decide +kernel)
theorem b8range : Pass ((tape 16).range rates 16 8 28) 8192 := .add b8range_6 (by decide +kernel)

theorem b8ok : PagePass (tape 16) rates 16 8 28 := ⟨b8range,by decide +kernel⟩
theorem b9range_0 : Pass ((tape 16).range rates 16 9 28) 300 := .add .first (by decide +kernel)
theorem b9range : Pass ((tape 16).range rates 16 9 28) 8192 := .add b9range_0 (by decide +kernel)

theorem b9ok : PagePass (tape 16) rates 16 9 28 := ⟨b9range,by decide +kernel⟩
theorem b10range : Pass ((tape 16).range rates 16 10 28) 8192 := .add .first (by decide +kernel)

theorem b10ok : PagePass (tape 16) rates 16 10 28 := ⟨b10range,by decide +kernel⟩
theorem x32range : Pass ((tape 32).range rates 32 1 28) 8192 := .add .first (by decide +kernel)

theorem x32ok : PagePass (tape 32) rates 32 1 28 := ⟨x32range,by decide +kernel⟩
theorem x64range : Pass ((tape 64).range rates 64 1 28) 8192 := .add .first (by decide +kernel)

theorem x64ok : PagePass (tape 64) rates 64 1 28 := ⟨x64range,by decide +kernel⟩

end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N28
