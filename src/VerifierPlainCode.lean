import VerifierLayerCode

/-! One loop trip in the actual plain-chain group. The end of
ChainDigit falls through to two stores and the mask update. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LayerDraw (part partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

abbrev init.res : Result := eval% ((symRun {} (part 186 4) 8920 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem init : (symRun {} (part 186 4) 8920 4) = some init.res := Eq.refl (some init.res)
#print axioms init
abbrev load.res : Result := eval% ((symRun {} (part 190 21) 8936 21).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem load : (symRun {} (part 190 21) 8936 21) = some load.res := Eq.refl (some load.res)
#print axioms load
abbrev save.res : Result := eval% ((symRun {} (part 250 9) 9176 9).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem save : (symRun {} (part 250 9) 9176 9) = some save.res := Eq.refl (some save.res)
#print axioms save

theorem chainAt : CodeAt image 9020 (ChainDigit.code.take 39) := partAt 211 39 (by decide)

#print axioms init
#print axioms load
#print axioms save
#print axioms chainAt
end Alias29.U2752.Verifier.Plain
