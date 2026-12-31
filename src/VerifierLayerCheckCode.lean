import VerifierLayerCode
import CoverageRun

/-! Check the reconstructed sibling, save it for the first parent
and test coverage. The verifier replaces the coverage routine's RET
with a branch to the plain chains. -/
namespace Alias29.U2752.Verifier.LayerCheck
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LayerDraw (part partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

abbrev load.res : Result := eval% ((symRun {} (part 134 7) 8712 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem load : (symRun {} (part 134 7) 8712 7) = some load.res := Eq.refl (some load.res)
#print axioms load
abbrev restore.res : Result := eval% ((symRun {} (part 141 7) 8740 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem restore : (symRun {} (part 141 7) 8740 7) = some restore.res := Eq.refl (some restore.res)
#print axioms restore
abbrev test.res : Result := eval% ((symRun {} (part 148 4) 8768 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem test : (symRun {} (part 148 4) 8768 4) = some test.res := Eq.refl (some test.res)
#print axioms test
abbrev stopHigh.res : Result := eval% ((symRun {} (part 152 3) 8784 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem stopHigh : (symRun {} (part 152 3) 8784 3) = some stopHigh.res := Eq.refl (some stopHigh.res)
#print axioms stopHigh
abbrev save.res : Result := eval% ((symRun { noAlias := true } (part 155 8) 8796 8).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem save : (symRun { noAlias := true } (part 155 8) 8796 8) = some save.res := Eq.refl (some save.res)
#print axioms save
abbrev testCover.res : Result := eval% ((symRun {} (part 182 1) 8904 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem testCover : (symRun {} (part 182 1) 8904 1) = some testCover.res := Eq.refl (some testCover.res)
#print axioms testCover
abbrev stopCover.res : Result := eval% ((symRun {} (part 183 3) 8908 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem stopCover : (symRun {} (part 183 3) 8908 3) = some stopCover.res := Eq.refl (some stopCover.res)
#print axioms stopCover

theorem inlineAt : CodeAt image 8828 (VerifyCoverage.code.take 19) := partAt 163 19 (by decide)

#print axioms load
#print axioms restore
#print axioms save
#print axioms inlineAt
end Alias29.U2752.Verifier.LayerCheck
