import Alias29TreeStep
import Alias29PkMath
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
def P_F : Nat := 131 * 2 ^ 121 - 33
def mulmodC := unpack 32 50 Sections.CODE_mulmod
def coefsC := unpack 32 80 Sections.CODE_coefs
def polyAtC := unpack 32 21 Sections.CODE_poly_at
private def mmA : List (BitVec 32) := mulmodC.take 16
private def mmB : List (BitVec 32) := (mulmodC.drop 16).take 7
private def mmC : List (BitVec 32) := (mulmodC.drop 23).take 11
private def mmD : List (BitVec 32) := (mulmodC.drop 34).take 15
shrincs_block mmSymA := symRun {} mmA 0x1000#64 30
shrincs_block mmSymB := symRun {} mmB 0x1000#64 30
shrincs_block mmSymC := symRun {} mmC 0x1000#64 30
shrincs_block mmSymD := symRun {} mmD 0x1000#64 30
end Alias29.Images.FieldTree
