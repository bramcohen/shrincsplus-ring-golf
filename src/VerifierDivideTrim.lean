import VerifierDivideLoop

/-! Account for both forward branches in the one-limb trim at either site.
The second branch protects the last limb of an all-zero quotient. -/
namespace Alias29.U2752.Verifier.FirstDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open DivideMem DivideLoop DivideBody DivideRun
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- Indices are zero-based, so a top index of zero means one limb. -/
def lastIndex (m high : Nat) := if high = 0 then m - 1 else m
def trimCost (m high : Nat) := if high = 0 then if m = 0 then 3 else 4 else 2

structure Trimmed (s t : MachineState) (m high : Nat) (nextPC : Word := 6004) : Prop where
  pc : t.pc = nextPC
  cursor : t.getReg .x11 = addrOf 0x6000 (lastIndex m high)
  top : t.getReg .x18 = BitVec.ofNat 64 high
  regs : RegsPreserved [.x11,.x18] s t
  mem : ∀ p, t.getMem p = s.getMem p

private theorem bn_mem (s : MachineState) (p : Word) : (bn s).getMem p = s.getMem p := by
  unfold bn; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getMem_setPC]

private theorem be_mem (s : MachineState) (p : Word) : (be s).getMem p = s.getMem p := by
  unfold be; simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getMem_setPC]

private theorem ad_mem (s : MachineState) (p : Word) : (ad s).getMem p = s.getMem p := by
  simp only [ad, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]

variable {s : MachineState} {m high : Nat}

theorem trimAt {p : Word} (site : CodeAt image p trimCode)
    (pc : s.pc = p) (hm : m ≤ 50) (x11 : s.getReg .x11 = addrOf 0x6000 m)
    (x31 : s.getReg .x31 = addrOf 0x6000 0)
    (word : (s.getWord32 (addrOf 0x6000 m)).toNat = high) :
    ∃ t, Steps image s (trimCost m high) (trimCost m high) t ∧ Trimmed s t m high (p + 16) := by
  have load : Steps image s 1 1 (tr1 s) := by
    refine step site 0 (.LWU .x18 .x11 0) (by simp [pc]) rfl ?_
    apply if_pos
    change accessValid (s.getReg .x11 + signExtend12 0) 4 = true
    rw [se0, add_zero, x11]; exact CopyHigh.span_valid _ hm
  have test : Steps image (tr1 s) 1 1 (bn (tr1 s)) :=
    step site 1 (.BNE .x18 .x0 12) (by rw [tr1_pc, pc]) rfl rfl
  have top : (tr1 s).getReg .x18 = BitVec.ofNat 64 high := by
    rw [tr1_x18, x11, ← word]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
  have small : high < 2^64 := by
    rw [← word]
    exact (s.getWord32 _).isLt.trans (by decide)
  have zero : (tr1 s).getReg .x18 = 0#64 ↔ high = 0 := by
    rw [top, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; rfl
  have left : (bn (tr1 s)).getReg .x11 = addrOf 0x6000 m := by
    rw [bn_reg, tr1_other _ _ (by decide), x11]
  have right : (bn (tr1 s)).getReg .x31 = addrOf 0x6000 0 := by
    rw [bn_reg, tr1_other _ _ (by decide), x31]
  have rest : RegsPreserved [.x11,.x18] s (bn (tr1 s)) := by
    intro i hi
    simp at hi
    rw [bn_reg, tr1_other _ _ hi.2]
  by_cases hz : high = 0
  · have next : (bn (tr1 s)).pc = p + 8 := by
      rw [bn_fall _ (zero.mpr hz), tr1_pc, pc, BitVec.add_assoc]; rfl
    have branch : Steps image (bn (tr1 s)) 1 1 (be (bn (tr1 s))) :=
      step site 2 (.BEQ .x11 .x31 8) next rfl rfl
    have first := (load.trans test).trans branch
    rw [trimCost, if_pos hz]
    cases m with
    | zero =>
      refine ⟨_, first, ?_, ?_, ?_, ?_, ?_⟩
      · rw [be_taken _ (left.trans right.symm), next, BitVec.add_assoc]; rfl
      · rw [be_reg, left, lastIndex, if_pos hz]
      · rw [be_reg, bn_reg, top]
      · intro i hi; rw [be_reg, rest i hi]
      · intro p; rw [be_mem, bn_mem, tr1_mem]
    | succ k =>
      have ne := addr_ne 0x6000 (k+1) 0 (by omega) (by decide) (by omega)
      have here : (be (bn (tr1 s))).pc = p + 12 := by
        rw [be_fall _ (by rw [left, right]; exact ne), next, BitVec.add_assoc]; rfl
      have move : Steps image (be (bn (tr1 s))) 1 1 (ad (be (bn (tr1 s)))) :=
        step site 3 (.ADDI .x11 .x11 0xffc) here rfl rfl
      refine ⟨_, first.trans move, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ad_pc, here, BitVec.add_assoc]; rfl
      · rw [ad_x11, be_reg, left, addr_pred _ _ (by omega), lastIndex, if_pos hz]
        rfl
      · rw [ad_other _ _ (by decide), be_reg, bn_reg, top]
      · intro i hi
        rw [ad_other _ _ (by simp at hi; exact hi.1), be_reg, rest i hi]
      · intro p; rw [ad_mem, be_mem, bn_mem, tr1_mem]
  · rw [trimCost, if_neg hz]
    refine ⟨_, load.trans test, ?_, ?_, ?_, rest, ?_⟩
    · rw [bn_taken _ (mt zero.mp hz), tr1_pc, pc, BitVec.add_assoc]; rfl
    · rw [left, lastIndex, if_neg hz]
    · rw [bn_reg, top]
    · intro p; rw [bn_mem, tr1_mem]

theorem trim (pc : s.pc = 5988) (hm : m ≤ 50) (x11 : s.getReg .x11 = addrOf 0x6000 m)
    (x31 : s.getReg .x31 = addrOf 0x6000 0)
    (word : (s.getWord32 (addrOf 0x6000 m)).toNat = high) :
    ∃ t, Steps image s (trimCost m high) (trimCost m high) t ∧ Trimmed s t m high :=
  trimAt trim_at pc hm x11 x31 word

end Alias29.U2752.Verifier.FirstDivide
