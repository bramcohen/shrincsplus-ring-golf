import Alias29TreeStep
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 3500
set_option maxHeartbeats 145000

def field (i : Nat) (v : Word) :=
  ∀ j : Fin 8, (top[i+j.val]?).getD 0 = v.extractLsb' (8*j.val) 8

theorem metaWord {s : MachineState} {m : Mode} (h : At s m.metaPtr top) (i : Nat)
    (hi : i ≤ 120) (hal : i % 8 = 0) (v : Word) (e : field i v) :
    s.getMem (BitVec.ofNat 64 m.metaPtr + BitVec.ofNat 64 i) = v := by
  rw [←BitVec.ofNat_add]
  have mc : m.metaPtr%8=0 ∧ m.metaPtr+128<2^64 := by cases m <;> decide
  refine word64 _ _ _ (by omega) (by omega) ?_
  intro j hj
  have b : i+j < top.length := by rw [show top.length = 128 from unpack_len ..];omega
  rw [Nat.add_assoc,h _ b]
  have f := e ⟨j,hj⟩
  simp only [List.getElem?_eq_getElem b,Option.getD_some] at f
  exact f

theorem topRow {s : MachineState} {m : Mode} (h : At s m.metaPtr top) : MetaR s m.metaPtr 3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change s.getMem (BitVec.ofNat 64 m.metaPtr) = 9#64
    simpa only [BitVec.add_zero,BitVec.ofNat_eq_ofNat] using
      metaWord h 0 (by decide) (by decide) 9 (by unfold field;decide +kernel)
  · exact metaWord h 8 (by decide) (by decide) 412 (by unfold field;decide +kernel)
  · exact metaWord h 24 (by decide) (by decide) 22 (by unfold field;decide +kernel)
  · exact metaWord h 32 (by decide) (by decide) 43 (by unfold field;decide +kernel)
  · exact metaWord h 104 (by decide) (by decide) 312 (by unfold field;decide +kernel)
  · exact metaWord h 112 (by decide) (by decide) 11744 (by unfold field;decide +kernel)

def Mode.frame (m : Mode) := m.sp-112
theorem Mode.feasible (m : Mode) : m.frame%8=0 ∧ 0x200000 ≤ m.frame ∧ m.frame+112 ≤ MEMORY_BYTES ∧
    m.metaPtr%8=0 ∧ 0x200000 ≤ m.metaPtr ∧ m.metaPtr+128 ≤ MEMORY_BYTES ∧
    m.frame+112 = m.sp ∧ m.frame+112 ≤ m.metaPtr ∧ m.frame+112 ≤ m.profilePtr := by
  cases m <;> decide

abbrev Regs (m : Mode) (i : Nat) (s : MachineState) :=
  TreeRegs s m.frame 3 0 327680 m.metaPtr (-1) (-1) i
def slot (i : Nat) := leafSlot 3 i
theorem slot_eq (i : Nat) : slot i = if i < 312 then 512+i else 256+(i-156) := by
  unfold slot leafSlot shallow leafIdx
  change 2 ^ (9 - (if 312 ≤ i then 1 else 0)) + (if 312 ≤ i then 156+(i-312) else i) = _
  split_ifs <;> omega
theorem range {i : Nat} (hi : i < 412) : 412 ≤ slot i ∧ slot i < 824 := by rw [slot_eq];split <;> omega
theorem distinct {i j : Nat} (hi : i < 412) (hj : j < 412) (h : slot i = slot j) : i = j := by
  rw [slot_eq,slot_eq] at h
  split_ifs at h <;> omega
#print axioms topRow
end Alias29.Images.Tree
