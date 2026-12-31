import Alias29TreePackets
import Alias29TreeMul
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
theorem bv_and_not_one_of_even {a : Word} (h : a.toNat % 2 = 0) : a &&& ~~~1#64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    have ha0 : a.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]; simp [h]
    have ha0' : a[0] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact ha0
    simp [ha0']
  · simp [hi0]

def StackOK (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 8 = 0 ∧ 0x200000 + n ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ MEMORY_BYTES
/-- The `n` bytes below the stack pointer. -/
def stk (s : MachineState) (n : Nat) : Nat × Nat := ((s.getReg .x2).toNat - n, (s.getReg .x2).toNat)
def NodeRegs (s : MachineState) (a b c : Reg) (nd : Node) : Prop :=
  s.getReg a = nodeLo0 nd ∧ s.getReg b = nodeLo1 nd ∧ s.getReg c = BitVec.ofNat 64 (nodeHiBit nd)
def NodeAt (s : MachineState) (addr : Word) (nd : Node) : Prop :=
  s.getMem addr = nodeLo0 nd ∧
  s.getMem (addr + 8#64) = nodeLo1 nd ∧
  s.getMem (addr + 16#64) = BitVec.ofNat 64 (nodeHiBit nd)

def polyAt (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * polyAt x cs) % P_F

theorem polyAt_lt (x : Nat) (cs : List Nat) : polyAt x cs < P_F := by
  cases cs
  · exact show 0 < P_F by decide
  · exact Nat.mod_lt _ (by decide : 0 < P_F)

/-- The three words of a field element. -/
theorem node_nat {x : Nat} (hx : x < P_F) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 x ∧ nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧
    nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128 := by
  have hP : P_F < 2 ^ 129 := by norm_num [P_F]
  have e : (BitVec.ofNat 129 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo0, BitVec.extractLsb'_toNat, e]; simp
  · apply BitVec.eq_of_toNat_eq; rw [nodeLo1, BitVec.extractLsb'_toNat, e, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  · rw [nodeHiBit, BitVec.getLsbD, e, Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]
    have : x / 2 ^ 128 < 2 := by omega
    split_ifs <;> omega

theorem nodeRegs_nat {s : MachineState} {a b c : Reg} {x : Nat} (hx : x < P_F) (h : NatRegs s a b c x) : NodeRegs s a b c (BitVec.ofNat 129 x) := by
  obtain ⟨h0, h1, h2⟩ := node_nat hx
  rw [NodeRegs, h0, h1, h2]; exact h

#print axioms bv_and_not_one_of_even
#print axioms polyAt_lt
#print axioms node_nat
#print axioms nodeRegs_nat
end Alias29.Images.FieldTree
