import Alias29TreePackets
import Alias29TreeMul
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
abbrev FIELD_poly_at := 0x208#64
open Alias29.Images.Tree (coefBufA coefBufB)
def NodeRegs (s : MachineState) (a b c : Reg) (nd : Node) : Prop :=
 s.getReg a = nodeLo0 nd ∧ s.getReg b = nodeLo1 nd ∧ s.getReg c = BitVec.ofNat 64 (nodeHiBit nd)
def NodeAt (s : MachineState) (addr : Word) (nd : Node) : Prop :=
 s.getMem addr = nodeLo0 nd ∧
 s.getMem (addr + 8#64) = nodeLo1 nd ∧
 s.getMem (addr + 16#64) = BitVec.ofNat 64 (nodeHiBit nd)
abbrev CBuf (b : Word) : Prop := b = coefBufA ∨ b = coefBufB ∨ b = 0x6400#64
structure CoefAt (s : MachineState) (a : Word) (cs : List Nat) : Prop where
 pos : 1 ≤ cs.length
 len : cs.length ≤ 25
 lt : ∀ x ∈ cs, x < P_F
 mem : ∀ i < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 (cs.getD i 0))
 last : s.getMem (a + 800#64) = a + BitVec.ofNat 64 (32 * (cs.length - 1))
macro "lane_ne" : tactic => `(tactic| (intro h; replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega))
macro "lane_acc" : tactic => `(tactic| (apply accessValid_of_nat <;> simp only [wadd, wof] <;> omega))
private def paA : List (BitVec 32) := polyAtC.take 10
private def paB : List (BitVec 32) := (polyAtC.drop 10).take 3
private def paC : List (BitVec 32) := (polyAtC.drop 14).take 2
private def paD : List (BitVec 32) := (polyAtC.drop 16).take 4
shrincs_block paSymA := symRun { noAlias := true } paA 0x1000#64 30
shrincs_block paSymB := symRun {} paB 0x1000#64 30
shrincs_block paSymC := symRun {} paC 0x1000#64 30
shrincs_block paSymD := symRun {} paD 0x1000#64 30
end Alias29.Images.FieldTree
