import LateDirectFrames26

namespace Uniform2754.LateProduct.Fast.Bank.Run.Shared.N26
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

private abbrev Q (u b : Nat) := PagePass (tape u) rates u b 26

theorem x16ok : Q 16 1 := .mkD (.s1 8192 .first)
theorem b2ok : Q 16 2 := .mkD (.s1 8192 (.s1 300 .first))
theorem b3ok : Q 16 3 := .mkD (.s1 8192 (.s1 300 .first))
theorem b4ok : Q 16 4 := .mkD (.s1 8192 (.s1 2100 (.s2 300 (.s4 300 .first))))
theorem b5ok : Q 16 5 := .mkD (.s1 8192 (.s1 300 .first))
theorem b6ok : Q 16 6 := .mkD (.s1 8192 (.s1 2100 (.s2 300 (.s4 300 .first))))
theorem b7ok : Q 16 7 := .mkD (.s1 8192 (.s1 300 .first))
theorem b8ok : Q 16 8 := .mkD (.s1 8192 (.s1 2100 (.s2 300 (.s4 300 .first))))
theorem b9ok : Q 16 9 := .mkD (.s1 8192 (.s1 300 .first))
theorem b10ok : Q 16 10 := .mkD (.s1 8192 .first)
theorem x32ok : Q 32 1 := .mkD (.s1 8192 .first)
theorem x64ok : Q 64 1 := .mkD (.s1 8192 .first)

end Uniform2754.LateProduct.Fast.Bank.Run.Shared.N26
