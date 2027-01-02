import OwnerMatchedCode2752
import TopTwins

/-! Shared END store, followed by the relative resume, seek and use branches. -/

namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

open TopTwins (charge endWord)

def destination (b : Word) (i : Nat) (mode : Word) :=
  if mode = 0 then loc b 18 else if mode = 1 then b else loc b (i+118)

private theorem step (h : Site b i) (k : Nat) {op : Instr}
    (pc : s.pc = loc b (i+k)) (dec : (code i)[k]?.bind decodeInstruction = some (.base op))
    (action : ordinaryStep s (.base op) = some t) (cost : instructionCycles (.base op) = 1) :
    Steps Signer.image s 1 1 t := by
  cases e : (code i)[k]? with
  | none => rw [e] at dec; cases dec
  | some x =>
    rw [e] at dec
    have fetched := (CodeAt.fetch_at h.image k x e s (by rw [shift,pc])).trans dec
    exact (Steps.step fetched action (.refl _)).of_eq rfl cost

private theorem Site.index (h : Site b i) : i = 90 ∨ i = 99 ∨ i = 115 := by
  cases h with
  | owner => exact .inl rfl
  | lower site => cases site <;> decide

private theorem modeStep (h : Site b i) (pc : s.pc = loc b (i+56)) :
    Steps Signer.image s 1 1
      (s.setPC (if s.getReg .x7 = 0 then loc b 18 else loc b (i+57))) := by
  have inst : ∃ d, (code i)[56]?.bind decodeInstruction = some (.base (.BEQ .x7 .x0 d)) ∧
      loc b (i+56) + signExtend13 d = loc b 18 := by
    rcases h.index with rfl|rfl|rfl
    · exact ⟨-512,rfl,by unfold loc; rw [BitVec.add_assoc]; rfl⟩
    · exact ⟨-548,rfl,by unfold loc; rw [BitVec.add_assoc]; rfl⟩
    · exact ⟨-612,rfl,by unfold loc; rw [BitVec.add_assoc]; rfl⟩
  obtain ⟨d,dec,jump⟩ := inst
  refine step h 56 pc dec ?_ rfl
  rw [classify_sound (m := .branch .eq .x7 .x0 (signExtend13 d)) rfl,
    Micro.exec,CmpOp.eval,pc,jump,if_congr beq_iff_eq rfl rfl,
    show loc b (i+56)+4 = loc b (i+57) from shift 1]
  rfl

private theorem nextStep (h : Site b i) (pc : s.pc = loc b (i+58))
    (mode : s.getReg .x16 = s.getReg .x7-1) :
    Steps Signer.image s 1 1
      (s.setPC (if s.getReg .x7 = 1 then b else loc b (i+59))) := by
  have inst : ∃ d, (code i)[58]?.bind decodeInstruction = some (.base (.BEQ .x16 .x0 d)) ∧
      loc b (i+58) + signExtend13 d = loc b 0 := by
    rcases h.index with rfl|rfl|rfl
    · exact ⟨-592,rfl,by unfold loc; rw [BitVec.add_assoc]; rfl⟩
    · exact ⟨-628,rfl,by unfold loc; rw [BitVec.add_assoc]; rfl⟩
    · exact ⟨-692,rfl,by unfold loc; rw [BitVec.add_assoc]; rfl⟩
  obtain ⟨d,dec,jump⟩ := inst
  refine step h 58 pc dec ?_ rfl
  have eq : s.getReg .x16 = s.getReg .x0 ↔ s.getReg .x7 = 1 := by
    rw [mode,show s.getReg .x0 = 0 from rfl]
    rw [BitVec.sub_eq_add_neg,show (0 : Word) = 1 + (-1) by decide]
    exact BitVec.add_left_inj _
  rw [classify_sound (m := .branch .eq .x16 .x0 (signExtend13 d)) rfl,
    Micro.exec,CmpOp.eval,pc,jump,if_congr (beq_iff_eq.trans eq) rfl rfl,
    show loc b 0 = b from BitVec.add_zero b,
    show loc b (i+58)+4 = loc b (i+59) from shift 1]

abbrev saveEnd.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x8) (.c 32#64))
  ⟨⟨{ RegFile.init with r16 := e0 }, [(⟨(some (.reg .x4)), 0#64⟩, (.bin (.st .w 4) (.ld (.reg .x4)) e0))], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 4#64⟩ 4]⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem saveEnd : (symRun {} ((TopTwins.code.drop 11).take 2) 4096 2) = some saveEnd.res := by rfl

structure Written (b : Word) (i : Nat) (s t : MachineState) : Prop where
  pc : t.pc = destination b i (s.getReg .x7)
  regs : RegsPreserved [.x16] s t
  cursor : t.getReg .x16 = if s.getReg .x7 = 0 then s.getReg .x8 + 32 else s.getReg .x7 - 1
  mem : ∀ p, t.getMem p = if p = s.getReg .x4 then endWord s else s.getMem p

theorem finish (h : Site b i) (pc : s.pc = loc b (i+54)) (frame : TopTwins.Frame s) :
    ∃ t, Steps Signer.image s (charge (s.getReg .x7)) (charge (s.getReg .x7)) t ∧
      Written b i s t := by
  have blk : CodeAt Signer.image (loc b (i+54)) ((TopTwins.code.drop 11).take 2) := by
    have sub := CodeAt.sub h.image 54 2 (by rw [code_length]; decide)
    rw [shift] at sub
    exact sub
  have first := symRun_reloc saveEnd rfl blk s pc frame.validSave
  rw [← shift 54,bv_reloc_off _ _ _ 224 (by simp [saveEnd.res,E.eval]),
    show loc b i+224 = loc b (i+56) from shift 56] at first
  let u := saveEnd.res.st.toState s (loc b (i+56))
  have branch := modeStep (s := u) h rfl
  have kept : RegsPreserved [.x16] s u := SymState.regsPreserved rfl s _
  rw [kept .x7 (by decide)] at branch
  by_cases z : s.getReg .x7 = 0
  · rw [if_pos z] at branch
    rw [charge, if_pos z]
    refine ⟨_,first.trans branch,?_,fun r hr => kept r hr,?_,fun p => TopTwins.save_mem s p (loc b (i+56))⟩
    · rw [destination,if_pos z]; rfl
    · rw [if_pos z]; rfl
  rw [if_neg z] at branch
  let v := u.setPC (loc b (i+57))
  let a := (v.setReg .x16 (s.getReg .x7 - 1)).setPC (loc b (i+58))
  have dec : Steps Signer.image v 1 1 a := by
    refine step h 57 (op := .ADDI .x16 .x7 (-1)) rfl rfl ?_ rfl
    rw [classify_sound (m := .alu .x16 .add (.reg .x7) (.imm (-1))) rfl,
      Micro.exec,Src.eval,Src.eval,BinOp.eval,show v.getReg .x7 = s.getReg .x7 from rfl,
      show v.pc = loc b (i+57) from rfl,show loc b (i+57)+4 = loc b (i+58) from shift 1]
    unfold a; rw [BitVec.sub_eq_add_neg]
  have last := nextStep (s := a) h rfl rfl
  have before := (first.trans branch).trans dec
  have keep : RegsPreserved [.x16] s a := by
    intro r hr
    cases r <;> first | exact absurd (by decide) hr | rfl
  rw [keep .x7 (by decide)] at last
  by_cases one : s.getReg .x7 = 1
  · rw [if_pos one] at last
    rw [charge, if_neg z, if_pos one]
    refine ⟨_,before.trans last,?_,fun r hr => keep r hr,?_,fun p => TopTwins.save_mem s p (loc b (i+56))⟩
    · rw [destination,if_neg z,if_pos one]; rfl
    · rw [if_neg z]; rfl
  rw [if_neg one] at last
  let y := a.setPC (loc b (i+59))
  have jump : Steps Signer.image y 1 1 (y.setPC (loc b (i+118))) := by
    refine step h 59 (op := .JAL .x0 236) rfl rfl ?_ rfl
    change some (y.setPC (loc b (i+59)+236)) = _
    rw [show loc b (i+59)+236 = loc b (i+118) from shift 59]
  rw [charge, if_neg z, if_neg one]
  refine ⟨_,(before.trans last).trans jump,?_,fun r hr => keep r hr,?_,
    fun p => TopTwins.save_mem s p (loc b (i+56))⟩
  · rw [destination,if_neg z,if_neg one]; rfl
  · rw [if_neg z]; rfl

#print axioms finish

end Alias29.U2752.OwnerMatched
