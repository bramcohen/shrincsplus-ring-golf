import OwnerMatchedCode2752
import TopBatchTips2752

/-! The six callback trees install the same batch dispatch and the same
filter. Their two jumps back to seek account for the three tip sizes. -/
namespace Alias29.U2752.OwnerBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open TopBatch
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1700000

variable {b : Word} {i : Nat} {s t : MachineState}

def headCode (i : Nat) : List (BitVec 32) :=
  [0x00039a63,0x220d1463,0x000e0213,0x00100393,
    if i = 90 then 0xd99ff06f else if i = 99 then 0xd75ff06f else 0xd35ff06f] ++
  (TopBatch.code.drop 4).take 13 ++ [0x0c40006f]

def tailCode (i : Nat) : List (BitVec 32) :=
  [0x12620063] ++ (TopBatch.code.drop 52).take 13 ++
  [0xf06204e3,0x00100393,
    if i = 90 then 0xc5dff06f else if i = 99 then 0xc39ff06f else 0xbf9ff06f]

theorem head_at (h : Site b i) : CodeAt Signer.image (loc b (i+60)) (headCode i) := by
  cases h with
  | owner h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | lower h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem tail_at (h : Site b i) : CodeAt Signer.image (loc b (i+127)) (tailCode i) := by
  cases h with
  | owner h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | lower h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

def missCode : List (BitVec 32) := [0x00000513,0x0001b083,0x00008067]

theorem miss_at (h : Site b i) : CodeAt Signer.image (loc b (i+199)) missCode := by
  cases h with
  | owner h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | lower h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem index (h : Site b i) : i = 90 ∨ i = 99 ∨ i = 115 := by
  cases h with
  | owner => exact .inl rfl
  | lower h => cases h <;> decide

theorem step {j : Nat} {xs : List (BitVec 32)} (hc : CodeAt Signer.image (loc b j) xs)
    (k : Nat) {inst : Instr} (pc : s.pc = loc b (j+k))
    (dec : xs[k]?.bind decodeInstruction = some (.base inst))
    (exec : ordinaryStep s (.base inst) = some t) (cost : instructionCycles (.base inst) = 1) :
    Steps Signer.image s 1 1 t := by
  cases e : xs[k]? with
  | none => rw [e] at dec; cases dec
  | some x =>
    rw [e] at dec
    have hf := (CodeAt.fetch_at hc k x e s (by rw [shift,pc])).trans dec
    exact (Steps.step hf exec (.refl _)).of_eq rfl cost

/-- Match HT3 indices 4–16 to the caller's finish_list and tip code. -/
def tipBase (b : Word) (i : Nat) := loc b (i+61)

/-- The lower and owner trees skip old root pairs before the filter.
Its shared instructions consequently have a different base. -/
def filterBase (b : Word) (i : Nat) := loc b (i+76)

theorem first_test (h : Site b i) (pc : s.pc = loc b (i+60)) :
    Steps Signer.image s 1 1
      (s.setPC (if s.getReg .x7 = 0 then loc b (i+61) else loc b (i+65))) := by
  refine step (head_at h) 0 (inst := .BNE .x7 .x0 20) pc rfl ?_ rfl
  rw [classify_sound (m := .branch .ne .x7 .x0 20) rfl, Micro.exec, CmpOp.eval,pc,
    show s.getReg .x0 = 0 from rfl,if_congr bne_iff_ne rfl rfl,
    show loc b (i+60)+4 = loc b (i+61) from shift 1,
    show loc b (i+60)+20 = loc b (i+65) from shift 5]
  split_ifs <;> first | rfl | contradiction

theorem tip_site (h : Site b i) :
    TipSite Signer.image (tipBase b i) (loc b (i+60)) (atPC (filterBase b i) 51) := by
  refine ⟨?_,?_,?_⟩
  · have a := CodeAt.sub (head_at h) 5 13 (show 5+13 ≤ 19 by decide)
    rw [shift] at a
    unfold Slice atPC tipBase w
    rw [shift]
    exact a
  · intro u pc mode
    have start := first_test h pc
    rw [if_neg mode] at start
    unfold atPC tipBase w
    rw [shift]
    exact start
  · intro u pc
    unfold atPC tipBase w at pc
    rw [shift] at pc
    refine step (head_at h) 18 (inst := .JAL .x0 196) pc rfl ?_ rfl
    change some (u.setPC (u.pc + 196)) = _
    rw [pc,show loc b (i+61+17)+196 = loc b (i+127) from shift 49]
    unfold atPC filterBase w
    rw [shift]

private theorem tail (h : Site b i) (pc : s.pc = loc b (i+142)) :
    Steps Signer.image s 2 2 ((s.setReg .x7 1).setPC b) := by
  let u := (s.setReg .x7 1).setPC (loc b (i+143))
  have mode : Steps Signer.image s 1 1 u := by
    refine step (tail_at h) 15 (inst := .ADDI .x7 .x0 1) pc rfl ?_ rfl
    change some ((s.setReg .x7 1).setPC (s.pc+4)) = _
    rw [pc,show loc b (i+142)+4 = loc b (i+143) from shift 1]
  have inst : ∃ d, (tailCode i)[16]?.bind decodeInstruction = some (.base (.JAL .x0 d)) ∧
      loc b (i+143) + signExtend21 d = b := by
    rcases index h with rfl|rfl|rfl
    · exact ⟨-932,rfl,by unfold loc; rw [BitVec.add_assoc]; exact BitVec.add_zero b⟩
    · exact ⟨-968,rfl,by unfold loc; rw [BitVec.add_assoc]; exact BitVec.add_zero b⟩
    · exact ⟨-1032,rfl,by unfold loc; rw [BitVec.add_assoc]; exact BitVec.add_zero b⟩
  obtain ⟨d,dec,dest⟩ := inst
  have jump : Steps Signer.image u 1 1 (u.setPC b) := by
    refine step (tail_at h) 16 rfl dec ?_ rfl
    change some (u.setPC (loc b (i+143) + signExtend21 d)) = _
    rw [dest]
  exact mode.trans jump

theorem filter_site (h : Site b i) :
    FilterSite Signer.image (filterBase b i) (loc b (i+199)) (combine (tipBase b i)) b := by
  refine ⟨?_,?_,?_,?_⟩
  · have a := CodeAt.sub (tail_at h) 1 13 (show 1+13 ≤ 17 by decide)
    rw [shift] at a
    unfold Slice atPC filterBase w
    rw [shift]
    exact a
  · intro u pc
    unfold atPC filterBase w at pc ⊢
    rw [shift] at pc ⊢
    refine step (tail_at h) 0 (inst := .BEQ .x4 .x6 288) pc rfl ?_ rfl
    rw [classify_sound (m := .branch .eq .x4 .x6 288) rfl, Micro.exec,CmpOp.eval,
      if_congr beq_iff_eq rfl rfl,pc,show loc b (i+76+51)+288 = loc b (i+199) from shift 72,
      show loc b (i+76+51)+4 = loc b (i+128) from shift 1]
  · intro u pc
    unfold atPC filterBase w at pc
    rw [shift] at pc
    refine step (tail_at h) 14 (inst := .BEQ .x4 .x6 (-248)) pc rfl ?_ rfl
    rw [classify_sound (m := .branch .eq .x4 .x6 (-248)) rfl,Micro.exec,CmpOp.eval,
      if_congr beq_iff_eq rfl rfl,pc,show loc b (i+76+65)+4 = loc b (i+142) from shift 1]
    have back : loc b (i+76+65) + (-248) = loc b (i+79) := by
      rw [show loc b (i+76+65) = loc b (i+79) + 248 from (shift 62).symm,BitVec.add_assoc]
      exact BitVec.add_zero _
    rw [back]
    unfold combine atPC tipBase filterBase w
    rw [shift,shift]
  · intro u pc
    unfold atPC filterBase w at pc
    rw [shift] at pc
    exact tail h pc

end Alias29.U2752.OwnerBatch
