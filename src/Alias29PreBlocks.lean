import Alias29SrShared
import Alias29Cycles
import Alias29RetryProgram
namespace Alias29.Images.FieldTree.Pre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Dp (Ret MemEqOutside)
open Alias29.Images.Tree (htN)
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
abbrev ADDR_AUTH0 : Word := 0x1360#64
def CODE_hs_pre0 := unpack 32 55 Sections.CODE_hs_pre0
def CODE_hs_coefs := (unpack 32 21 Sections.CODE_sg_mt_pad).drop 13
abbrev SG_PC_hs_coefs : Word := 0x2038#64
set_option linter.unusedSimpArgs false
abbrev pP (i : Nat) : Word := Sign.PC_CODE_hs_pre0 + BitVec.ofNat 64 (4 * i)
abbrev pC (i n : Nat) : List (BitVec 32) := (CODE_hs_pre0.drop i).take n
shrincs_block q0 := symRun {} (pC 0 1) (pP 0) 60
shrincs_block q1 := symRun {} (pC 1 5) (pP 1) 60
shrincs_block q2 := symRun {} (pC 6 11) (pP 6) 60
shrincs_block q3 := symRun {} (pC 17 10) (pP 17) 60
shrincs_block q4 := symRun {} (pC 27 4) (pP 27) 60
shrincs_block q5 := symRun {} (pC 31 2) (pP 31) 60
shrincs_block q6 := symRun {} (pC 33 10) (pP 33) 60
shrincs_block q7 := symRun {} (pC 43 5) (pP 43) 60
shrincs_block q8 := symRun {} (pC 48 7) (pP 48) 60
shrincs_block hc5 := symRun {} (CODE_hs_coefs.take 6) SG_PC_hs_coefs 60
macro "pev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
 `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all,
   Oblig.holds, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])
end Alias29.Images.FieldTree.Pre
