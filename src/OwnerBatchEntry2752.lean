import OwnerBatchCode2752

/-! A callback tree can refuse its first-pass prefix on a twin.
Otherwise it starts the second pass at the last frame. -/
namespace Alias29.U2752.OwnerBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open TopBatch
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

variable {b : Word} {i : Nat} {s t : MachineState}

/-- The second branch of full is absent from HT3. -/
theorem twin_test (h : Site b i) (pc : s.pc = loc b (i+61)) :
    Steps Signer.image s 1 1
      (s.setPC (if s.getReg .x26 = 0 then loc b (i+62) else loc b (i+199))) := by
  refine step (head_at h) 1 (inst := .BNE .x26 .x0 552) pc rfl ?_ rfl
  rw [classify_sound (m := .branch .ne .x26 .x0 552) rfl, Micro.exec,CmpOp.eval,pc,
    show s.getReg .x0 = 0 from rfl,if_congr bne_iff_ne rfl rfl,
    show loc b (i+61)+4 = loc b (i+62) from shift 1,
    show loc b (i+61)+552 = loc b (i+199) from shift 138]
  split_ifs <;> first | rfl | contradiction

structure Restarted (b : Word) (s t : MachineState) : Prop where
  pc : t.pc = b
  frame : t.getReg .x4 = s.getReg .x28
  mode : t.getReg .x7 = 1
  regs : RegsPreserved [.x4,.x7] s t
  mem : t.mem = s.mem

theorem restart (h : Site b i) (pc : s.pc = loc b (i+62)) :
    ∃ t, Steps Signer.image s 3 3 t ∧ Restarted b s t := by
  let u := (s.setReg .x4 (s.getReg .x28)).setPC (loc b (i+63))
  have frame : Steps Signer.image s 1 1 u := by
    refine step (head_at h) 2 (inst := .ADDI .x4 .x28 0) pc rfl ?_ rfl
    rw [classify_sound (m := .alu .x4 .add (.reg .x28) (.imm 0#64)) rfl,
      Micro.exec,Src.eval,Src.eval,BinOp.eval,BitVec.add_zero,pc,
      show loc b (i+62)+4 = loc b (i+63) from shift 1]
  let v := (u.setReg .x7 1).setPC (loc b (i+64))
  have mode : Steps Signer.image u 1 1 v := by
    refine step (head_at h) 3 (inst := .ADDI .x7 .x0 1) rfl rfl ?_ rfl
    change some ((u.setReg .x7 1).setPC (loc b (i+63)+4)) = _
    rw [show loc b (i+63)+4 = loc b (i+64) from shift 1]
  have inst : ∃ d, (headCode i)[4]?.bind decodeInstruction = some (.base (.JAL .x0 d)) ∧
      loc b (i+64) + signExtend21 d = b := by
    rcases index h with rfl|rfl|rfl
    · exact ⟨-616,rfl,by unfold loc; rw [BitVec.add_assoc]; exact BitVec.add_zero b⟩
    · exact ⟨-652,rfl,by unfold loc; rw [BitVec.add_assoc]; exact BitVec.add_zero b⟩
    · exact ⟨-716,rfl,by unfold loc; rw [BitVec.add_assoc]; exact BitVec.add_zero b⟩
  obtain ⟨d,dec,dest⟩ := inst
  have jump : Steps Signer.image v 1 1 (v.setPC b) := by
    refine step (head_at h) 4 rfl dec ?_ rfl
    change some (v.setPC (loc b (i+64) + signExtend21 d)) = _
    rw [dest]
  refine ⟨_,(frame.trans mode).trans jump,rfl,rfl,rfl,?_,rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd (by decide) hr

theorem first_pass (h : Site b i) (pc : s.pc = loc b (i+60))
    (mode : s.getReg .x7 = 0) :
    Steps Signer.image s 2 2
      (s.setPC (if s.getReg .x26 = 0 then loc b (i+62) else loc b (i+199))) := by
  have a := first_test h pc
  rw [if_pos mode] at a
  exact a.trans (twin_test h rfl)

theorem full (h : Site b i) (pc : s.pc = loc b (i+60))
    (mode : s.getReg .x7 = 0) (clean : s.getReg .x26 = 0) :
    ∃ t, Steps Signer.image s 5 5 t ∧ Restarted b s t := by
  have a := first_pass h pc mode
  rw [if_pos clean] at a
  obtain ⟨u,run,back⟩ := restart (s := s.setPC (loc b (i+62))) h rfl
  exact ⟨u,a.trans run,back.pc,back.frame,back.mode,
    fun r hr => (back.regs r hr).trans MachineState.getReg_setPC,back.mem⟩

/-- The saved link is loaded from the active control block, so both
owner and lower control addresses are permitted. -/
structure Refused (s t : MachineState) : Prop where
  pc : t.pc = s.getMem (s.getReg .x3) &&& ~~~1#64
  link : t.getReg .x1 = s.getMem (s.getReg .x3)
  zero : t.getReg .x10 = 0
  regs : RegsPreserved [.x1,.x10] s t
  mem : t.mem = s.mem

theorem miss_return (h : Site b i) (pc : s.pc = loc b (i+199))
    (valid : accessValid (s.getReg .x3) 8 = true) :
    ∃ t, Steps Signer.image s 3 3 t ∧ Refused s t := by
  let u := (s.setReg .x10 0).setPC (loc b (i+200))
  have zero : Steps Signer.image s 1 1 u := by
    refine step (miss_at h) 0 (inst := .ADDI .x10 .x0 0) pc rfl ?_ rfl
    change some ((s.setReg .x10 0).setPC (s.pc+4)) = _
    rw [pc,show loc b (i+199)+4 = loc b (i+200) from shift 1]
  let v := (u.setReg .x1 (s.getMem (s.getReg .x3))).setPC (loc b (i+201))
  have link : Steps Signer.image u 1 1 v := by
    refine step (miss_at h) 1 (inst := .LD .x1 .x3 0) rfl rfl ?_ rfl
    rw [classify_sound (m := .load .d .x1 .x3 0#64) rfl,Micro.exec,
      show u.getReg .x3 = s.getReg .x3 from rfl,BitVec.add_zero,
      LoadKind.width,if_pos valid,show u.pc = loc b (i+200) from rfl,
      show loc b (i+200)+4 = loc b (i+201) from shift 1]
    rfl
  have ret := Steps.of_ret (miss_at h) 2 rfl v (shift 2).symm
  refine ⟨_,(zero.trans link).trans ret,rfl,rfl,rfl,?_,rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd (by decide) hr

theorem veto (h : Site b i) (pc : s.pc = loc b (i+60)) (mode : s.getReg .x7 = 0)
    (twins : s.getReg .x26 ≠ 0) (valid : accessValid (s.getReg .x3) 8 = true) :
    ∃ t, Steps Signer.image s 5 5 t ∧ Refused s t := by
  have a := first_pass h pc mode
  rw [if_neg twins] at a
  obtain ⟨u,r,out⟩ := miss_return (s := s.setPC (loc b (i+199))) h rfl valid
  exact ⟨u,a.trans r,out.pc,out.link,out.zero,fun x h => (out.regs x h).trans
    MachineState.getReg_setPC,out.mem⟩

end Alias29.U2752.OwnerBatch
