import LateDirectFrames28

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N28
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

private abbrev R (u b : Nat) := Pass ((tape u).range rates u b 28)
private abbrev Q (u b : Nat) := PagePass (tape u) rates u b 28

theorem x16range : R 16 1 8192 := .add .first (by decide +kernel)

theorem x16ok : Q 16 1 := ⟨x16range,by decide +kernel⟩
theorem b2range_0 : R 16 2 300 := .add .first (by decide +kernel)
theorem b2range_1 : R 16 2 600 := .add b2range_0 (by decide +kernel)
theorem b2range : R 16 2 8192 := .add b2range_1 (by decide +kernel)

theorem b2ok : Q 16 2 := ⟨b2range,by decide +kernel⟩
theorem b3range_0 : R 16 3 300 := .add .first (by decide +kernel)
theorem b3range : R 16 3 8192 := .add b3range_0 (by decide +kernel)

theorem b3ok : Q 16 3 := ⟨b3range,by decide +kernel⟩
theorem b4range_0 : R 16 4 300 := .add .first (by decide +kernel)
theorem b4range_1 : R 16 4 600 := .add b4range_0 (by decide +kernel)
theorem b4range_2 : R 16 4 900 := .add b4range_1 (by decide +kernel)
theorem b4range_3 : R 16 4 1200 := .add b4range_2 (by decide +kernel)
theorem b4range_4 : R 16 4 1500 := .add b4range_3 (by decide +kernel)
theorem b4range_5 : R 16 4 1800 := .add b4range_4 (by decide +kernel)
theorem b4range_6 : R 16 4 2100 := .add b4range_5 (by decide +kernel)
theorem b4range : R 16 4 8192 := .add b4range_6 (by decide +kernel)

theorem b4ok : Q 16 4 := ⟨b4range,by decide +kernel⟩
theorem b5range_0 : R 16 5 300 := .add .first (by decide +kernel)
theorem b5range : R 16 5 8192 := .add b5range_0 (by decide +kernel)

theorem b5ok : Q 16 5 := ⟨b5range,by decide +kernel⟩
theorem b6range_0 : R 16 6 300 := .add .first (by decide +kernel)
theorem b6range_1 : R 16 6 600 := .add b6range_0 (by decide +kernel)
theorem b6range_2 : R 16 6 900 := .add b6range_1 (by decide +kernel)
theorem b6range_3 : R 16 6 1200 := .add b6range_2 (by decide +kernel)
theorem b6range_4 : R 16 6 1500 := .add b6range_3 (by decide +kernel)
theorem b6range_5 : R 16 6 1800 := .add b6range_4 (by decide +kernel)
theorem b6range_6 : R 16 6 2100 := .add b6range_5 (by decide +kernel)
theorem b6range : R 16 6 8192 := .add b6range_6 (by decide +kernel)

theorem b6ok : Q 16 6 := ⟨b6range,by decide +kernel⟩
theorem b7range_0 : R 16 7 300 := .add .first (by decide +kernel)
theorem b7range : R 16 7 8192 := .add b7range_0 (by decide +kernel)

theorem b7ok : Q 16 7 := ⟨b7range,by decide +kernel⟩
theorem b8range_0 : R 16 8 300 := .add .first (by decide +kernel)
theorem b8range_1 : R 16 8 600 := .add b8range_0 (by decide +kernel)
theorem b8range_2 : R 16 8 900 := .add b8range_1 (by decide +kernel)
theorem b8range_3 : R 16 8 1200 := .add b8range_2 (by decide +kernel)
theorem b8range_4 : R 16 8 1500 := .add b8range_3 (by decide +kernel)
theorem b8range_5 : R 16 8 1800 := .add b8range_4 (by decide +kernel)
theorem b8range_6 : R 16 8 2100 := .add b8range_5 (by decide +kernel)
theorem b8range : R 16 8 8192 := .add b8range_6 (by decide +kernel)

theorem b8ok : Q 16 8 := ⟨b8range,by decide +kernel⟩
theorem b9range_0 : R 16 9 300 := .add .first (by decide +kernel)
theorem b9range : R 16 9 8192 := .add b9range_0 (by decide +kernel)

theorem b9ok : Q 16 9 := ⟨b9range,by decide +kernel⟩
theorem b10range : R 16 10 8192 := .add .first (by decide +kernel)

theorem b10ok : Q 16 10 := ⟨b10range,by decide +kernel⟩
theorem x32range : R 32 1 8192 := .add .first (by decide +kernel)

theorem x32ok : Q 32 1 := ⟨x32range,by decide +kernel⟩
theorem x64range : R 64 1 8192 := .add .first (by decide +kernel)

theorem x64ok : Q 64 1 := ⟨x64range,by decide +kernel⟩

end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N28
