import Mathlib.Data.List.GetD
import Alias29SrShared
import Alias29SrHash
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrBatch
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
end Alias29.Images.FieldTree.Sr
end E1SrBatch
section E1SrBatchBlk
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp Alias29.Images.Startup
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
abbrev bs (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n
abbrev bm (i n : Nat) : List (BitVec 32) := (CODE_ms_mark.drop i).take n
shrincs_block ms2F := symRun {} (bs 132 4) 0x1000#64 9
shrincs_block ms2Z := symRun {} (bs 175 3) 0x1000#64 9
shrincs_block ms2T := symRun {} (bs 284 3) 0x1000#64 9
shrincs_block ms2H := symRun {} (bs 188 1) 0x1000#64 9
shrincs_block ms2H1 := symRun {} (bs 189 11) 0x1000#64 11
shrincs_block ms2M := symRun {} (bm 9 1) 0x1000#64 9
shrincs_block ms2M1 := symRun { noAlias := true } (bm 10 17) 0x1000#64 17
variable {image : Image} {b : Word}
abbrev hlA (w : Word) : Word := (w <<< 48) >>> 45
abbrev mwA (a3 x : Word) : Word := a3 + ((x + 18446744073709551615#64) <<< 1 + x + 18446744073709551615#64) <<< 3 + 16#64
abbrev riA (w : Word) : Word := ((w <<< 32) >>> 48) <<< 3
macro "sr_ev" b:ident : tactic => `(tactic| simp only [Result.obligs, SymState.toState_getMem, $b:ident, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN,
 evL _ 48 (by decide), evL _ 32 (by decide), evL _ 3 (by decide), evL _ 1 (by decide), evR _ 45 (by decide), evR _ 48 (by decide), hlA, riA, mwA, BitVec.add_zero])
end Alias29.Images.FieldTree.Sr
end E1SrBatchBlk
