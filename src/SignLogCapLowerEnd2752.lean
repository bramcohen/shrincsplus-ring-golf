import SignLogCapLowerPlaced2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

open TopTwins (charge endWord)

private theorem step (installed : CodeAt SignerLog.image (loc b (i+54)) (((code i).drop 54).take 3)) {op : Instr}
    (pc : s.pc = loc b (i+56)) (dec : (((code i).drop 54).take 3)[2]?.bind decodeInstruction = some (.base op))
    (action : ordinaryStep s (.base op) = some t) (cost : instructionCycles (.base op) = 1) :
    Steps SignerLog.image s 1 1 t := by
  cases e : (((code i).drop 54).take 3)[2]? with
  | none => rw [e] at dec; cases dec
  | some x =>
    rw [e] at dec
    have fetched := (CodeAt.fetch_at installed 2 x e s (by rw [shift,pc])).trans dec
    exact (Steps.step fetched action (.refl _)).of_eq rfl cost

private theorem indices (h : Site b i) : i = 90 ∨ i = 99 ∨ i = 115 := by
  cases h with
  | owner => exact .inl rfl
  | lower site => cases site <;> decide

private theorem modeStep (h : Site b i) (installed : CodeAt SignerLog.image (loc b (i+54)) (((code i).drop 54).take 3)) (pc : s.pc = loc b (i+56)) :
    Steps SignerLog.image s 1 1
      (s.setPC (if s.getReg .x7 = 0 then loc b 18 else loc b (i+57))) := by
  have inst : ∃ d, (((code i).drop 54).take 3)[2]?.bind decodeInstruction = some (.base (.BEQ .x7 .x0 d)) ∧
      loc b (i+56) + signExtend13 d = loc b 18 := by
    rcases indices h with rfl|rfl|rfl
    · exact ⟨-512,rfl,by unfold loc; rw [BitVec.add_assoc]; rfl⟩
    · exact ⟨-548,rfl,by unfold loc; rw [BitVec.add_assoc]; rfl⟩
    · exact ⟨-612,rfl,by unfold loc; rw [BitVec.add_assoc]; rfl⟩
  obtain ⟨d,dec,jump⟩ := inst
  refine step installed pc dec ?_ rfl
  rw [classify_sound (m := .branch .eq .x7 .x0 (signExtend13 d)) rfl,
    Micro.exec,CmpOp.eval,pc,jump,if_congr beq_iff_eq rfl rfl,
    show loc b (i+56)+4 = loc b (i+57) from shift 1]
  rfl

theorem finish (h : Site b i) (installed : CodeAt SignerLog.image (loc b (i+54)) (((code i).drop 54).take 3))
    (z : s.getReg .x7 = 0) (pc : s.pc = loc b (i+54)) (frame : TopTwins.Frame s) :
    ∃ t, Steps SignerLog.image s (charge (s.getReg .x7)) (charge (s.getReg .x7)) t ∧
      Written b i s t := by
  have blk : CodeAt SignerLog.image (loc b (i+54)) ((TopTwins.code.drop 11).take 2) := by
    have sub := CodeAt.sub installed 0 2 (by rw [List.length_take,List.length_drop,code_length]; decide)
    rw [show loc b (i+54) + BitVec.ofNat 64 (4*0) = loc b (i+54) from BitVec.add_zero _] at sub
    exact sub
  have first := symRun_reloc saveEnd rfl blk s pc frame.validSave
  rw [← shift 54,bv_reloc_off _ _ _ 224 (by simp [saveEnd.res,E.eval]),
    show loc b i+224 = loc b (i+56) from shift 56] at first
  let u := saveEnd.res.st.toState s (loc b (i+56))
  have branch := modeStep (s := u) h installed rfl
  have kept : RegsPreserved [.x16] s u := SymState.regsPreserved rfl s _
  rw [kept .x7 (by decide)] at branch
  rw [if_pos z] at branch
  rw [charge, if_pos z]
  refine ⟨_,first.trans branch,?_,fun r hr => kept r hr,?_,fun p => TopTwins.save_mem s p (loc b (i+56))⟩
  · rw [destination,if_pos z]; rfl
  · rw [if_pos z]; rfl

#print axioms finish
end Alias29.U2752.OwnerMatched.Meter
