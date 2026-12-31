import Alias29TreePrf
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme
open Pk (bv_ult_eq)
open Alias29.Images.Tree (htN)
def grpLeaves (l g : Nat) : Nat := min 12 (htN l - 12 * g)
def grpCalls (l g : Nat) : Nat := grpLeaves l g + 1
def grpCoefs (l g : Nat) : Nat := 2 * grpLeaves l g + 1
def nGrps (l : Nat) : Nat := (htN l + 11) / 12
private def cfA1 : List (BitVec 32) := coefsC.take 13
private def cfA2 : List (BitVec 32) := (coefsC.drop 13).take 1
private def cfA3 : List (BitVec 32) := (coefsC.drop 14).take 25
private def cfE : List (BitVec 32) := (coefsC.drop 70).take 9
shrincs_block cfSymA1 := symRun {} cfA1 0x1000#64 30
shrincs_block cfSymA2 := symRun {} cfA2 0x1000#64 30
shrincs_block cfSymA3 := symRun { noAlias := true } cfA3 0x1000#64 30
shrincs_block cfSymE := symRun {} cfE 0x1000#64 30
end Alias29.Images.FieldTree
