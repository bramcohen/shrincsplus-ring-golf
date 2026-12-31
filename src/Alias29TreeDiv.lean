import Alias29TreePoly
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
abbrev FIELD_coefs := 0xc8#64
def coefsOf : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, X => X % P_F :: coefsOf n (X / P_F)
private def cfL1 : List (BitVec 32) := (coefsC.drop 54).take 2
private def cfL2 : List (BitVec 32) := (coefsC.drop 57).take 3
private def cfL3 : List (BitVec 32) := (coefsC.drop 61).take 4
shrincs_block cfSymL1 := symRun {} cfL1 0x1000#64 30
shrincs_block cfSymL2 := symRun {} cfL2 0x1000#64 30
shrincs_block cfSymL3 := symRun {} cfL3 0x1000#64 30
private def cfD1 : List (BitVec 32) := (coefsC.drop 46).take 8
private def cfD2 : List (BitVec 32) := (coefsC.drop 65).take 5
shrincs_block cfSymD1 := symRun {} cfD1 0x1000#64 30
shrincs_block cfSymD2 := symRun {} cfD2 0x1000#64 30
end Alias29.Images.FieldTree
