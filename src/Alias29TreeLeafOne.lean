import Alias29TreeLeafSim
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
open Alias29.Images.Tree (htN below_sp coefBufA coefBufB)
open Alias29.Images.Tree (shl_ofNat)
def FoldEntry (image : Image) (pc target : Word) (s : MachineState) (extra : Nat) : Prop :=
 ∃ t n, n ≤ 1 + extra ∧ Steps image s n n t ∧ t.pc = target ∧
   t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧ RegsPreserved [.x1, .x5] s t ∧ ∀ a, t.getMem a = s.getMem a
def FullRoute (image : Image) (T : TreeEnt) (l : Nat) : Prop :=
 ∀ s : MachineState, s.pc = T.ht_leaf + 0x114#64 → s.getReg .x8 = BitVec.ofNat 64 l →
   FoldEntry image (T.ht_leaf + 0x114#64) T.run_fold s 3
end Alias29.Images.FieldTree
