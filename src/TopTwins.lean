import TopTwinsScan

namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t u : MachineState} {im : Image} {base : Word} {n : Nat}

set_option maxHeartbeats 1200000
set_option maxRecDepth 8500

structure Frame (s : MachineState) : Prop where
  aligned : (s.getReg .x4).toNat % 8 = 0
  room : (s.getReg .x4).toNat + 8 ≤ MEMORY_BYTES

theorem Frame.validSave (h : Frame s) : save.res.obligs s := by
  refine ⟨h.aligned, ?_⟩
  change accessValid (s.getReg .x4 + 4) 4 = true
  obtain ⟨al, bound⟩ := h
  have small : MEMORY_BYTES < 2^64 := by decide
  have d : (4 : Word).toNat = 4 := rfl
  rw [accessValid, rangeValid, BitVec.toNat_add_of_lt (by omega), Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  constructor <;> omega

theorem Frame.saveSteps (h : Frame s) (block : CodeAt im base code) (pc : s.pc = base+44) :
    Steps im s 3 3 (save.res.st.toState s
      (if s.getReg .x7 = 0 then base-496 else base+56)) := by
  have run := symRun_reloc save rfl (CodeAt.sub block 11 3 (by decide)) s pc h.validSave
  have tgt : save.res.pc.eval s = if s.getReg .x7 = 0 then 3556 else 4108 := by
    simp only [save.res, E.eval, CmpOp.eval, beq_iff_eq]
    rfl
  rw [tgt] at run
  by_cases e : s.getReg .x7 = 0
  · rw [if_pos e, bv_reloc_off _ _ _ (-496) (by decide)] at run
    rw [if_pos e, BitVec.sub_eq_add_neg]
    exact run
  · rw [if_neg e, bv_reloc_off _ _ _ 56 (by decide)] at run
    rw [if_neg e]
    exact run

theorem againSteps (block : CodeAt im base code) (pc : s.pc = base+56) :
    Steps im s 2 2 (again.res.st.toState s
      (if s.getReg .x7 = 1 then base-568 else base+64)) := by
  have run := symRun_reloc again rfl (CodeAt.sub block 14 2 (by decide)) s pc trivial
  have eq (w : Word) : w + 0xffffffffffffffff#64 = 0 ↔ w = 1 := by
    rw [show (0 : Word) = 1 + 0xffffffffffffffff#64 by decide]
    exact BitVec.add_left_inj _
  have tgt : again.res.pc.eval s = if s.getReg .x7 = 1 then 3472 else 4104 := by
    simp only [← eq]
    simp only [again.res, E.eval, BinOp.eval, CmpOp.eval, beq_iff_eq]
    rfl
  rw [tgt] at run
  by_cases e : s.getReg .x7 = 1
  · rw [if_pos e, bv_reloc_off _ _ _ (-568) (by decide)] at run
    rw [if_pos e, BitVec.sub_eq_add_neg]
    exact run
  · rw [if_neg e, bv_reloc_off _ _ _ 64 (by decide)] at run
    rw [if_neg e]
    exact run

theorem jumpSteps (block : CodeAt im base code) (pc : s.pc = base+64) :
    Steps im s 1 1 (jump.res.st.toState s (base+236)) := by
  have run := symRun_reloc jump rfl (CodeAt.sub block 16 1 (by decide)) s pc trivial
  rw [bv_reloc_off _ _ _ 236 (by simp [jump.res, E.eval])] at run
  exact run

def target (b mode : Word) :=
  if mode = 0 then b-496 else if mode = 1 then b-568 else b+236

def charge (mode : Word) : Nat :=
  if mode = 0 then 3 else if mode = 1 then 5 else 6

def endWord (s : MachineState) :=
  replaceWord32 (s.getMem (s.getReg .x4)) 1 ((s.getReg .x8 + 32).truncate 32)

structure Saved (s t : MachineState) (b : Word) : Prop where
  pc : t.pc = target b (s.getReg .x7)
  regs : RegsPreserved [.x16] s t
  cursor : t.getReg .x16 = if s.getReg .x7 = 0 then s.getReg .x8 + 32 else s.getReg .x7 - 1
  mem : ∀ p, t.getMem p = if p = s.getReg .x4 then endWord s else s.getMem p

theorem save_mem (s : MachineState) (p pc : Word) :
    (save.res.st.toState s pc).getMem p =
      if p = s.getReg .x4 then endWord s else s.getMem p := by
  simp only [SymState.toState_getMem, save.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
  rfl

theorem Frame.finish (h : Frame s) (block : CodeAt im base code) (pc : s.pc = base+44) :
    ∃ t, Steps im s (charge (s.getReg .x7)) (charge (s.getReg .x7)) t ∧ Saved s t base := by
  have saveRun := h.saveSteps block pc
  by_cases z : s.getReg .x7 = 0
  · rw [if_pos z] at saveRun
    rw [charge, if_pos z]
    refine ⟨_,saveRun, ?_,SymState.regsPreserved rfl s _,?_,fun p => save_mem s p _⟩
    · rw [target, if_pos z]
      rfl
    · rw [if_pos z]
      rfl
  rw [if_neg z] at saveRun
  let a := save.res.st.toState s (base+56)
  have regA : RegsPreserved [.x16] s a := SymState.regsPreserved rfl s _
  have againRun := againSteps (s := a) block rfl
  rw [regA .x7 (by decide)] at againRun
  have regB (p : Word) : RegsPreserved [.x16] s (again.res.st.toState a p) :=
    regA.trans (SymState.regsPreserved (clob := [.x16]) rfl a _) (by simp) (by simp)
  by_cases one : s.getReg .x7 = 1
  · rw [if_pos one] at againRun
    rw [charge, if_neg z, if_pos one]
    refine ⟨_,saveRun.trans againRun,?_,regB _,?_,fun p => save_mem s p (base+56)⟩
    · rw [target, if_neg z, if_pos one]
      rfl
    · simp only [if_neg z, BitVec.sub_eq_add_neg]
      rfl
  rw [if_neg one] at againRun
  rw [charge, if_neg z, if_neg one]
  let b := again.res.st.toState a (base+64)
  have jumpRun := jumpSteps (s := b) block rfl
  refine ⟨_,(saveRun.trans againRun).trans jumpRun,?_,?_,?_,fun p => save_mem s p (base+56)⟩
  · rw [target, if_neg z, if_neg one]
    rfl
  · exact (regB (base+64)).trans (SymState.regsPreserved (clob := [.x16]) rfl b _) (by simp) (by simp)
  · simp only [if_neg z, BitVec.sub_eq_add_neg]
    rfl

theorem Frame.steps (frame : Frame s) (h : Ready s n)
    (block : CodeAt im base code) (pc : s.pc = base) :
    ∃ u t k, Steps im s (k + charge (s.getReg .x7)) (k + charge (s.getReg .x7)) t ∧
      k ≤ 7*n+2 ∧ k + charge (s.getReg .x7) ≤ 7*n+8 ∧
      t.pc = target base (s.getReg .x7) ∧ RegsPreserved [.x16,.x19,.x26] s t ∧
      RegsPreserved [.x16,.x19,.x26] s u ∧ Outcome s u n ∧ Saved u t base := by
  obtain ⟨u,k,scan,bound,p,regs,out⟩ := h.scan block pc
  have fu : Frame u := by
    constructor <;> rw [regs .x4 (by decide)]
    exacts [frame.aligned, frame.room]
  obtain ⟨t,run,saved⟩ := fu.finish block p
  rw [regs .x7 (by decide)] at run
  have ch : charge (s.getReg .x7) ≤ 6 := by unfold charge; split_ifs <;> decide
  exact ⟨u,t,k,scan.trans run,bound,by omega,saved.pc.trans (by rw [regs .x7 (by decide)]),
    regs.trans saved.regs (by simp) (by simp),regs,out,saved⟩

structure Layout (s : MachineState) (n : Nat) : Prop extends Ready s n where
  frameAligned : (s.getReg .x4).toNat % 8 = 0
  before : (s.getReg .x4).toNat + 8 ≤ (s.getReg .x16).toNat

theorem Layout.frame (h : Layout s n) : Frame s := by
  have lo := h.before
  have hi := h.bound
  exact ⟨h.frameAligned, by omega⟩

theorem Layout.slot_bound (h : Layout s n) {i : Nat} (hi : i < n) :
    (slot s i).toNat = (s.getReg .x16).toNat + 32*i := by
  have e := h.entries
  have r := h.room
  have small : MEMORY_BYTES < 2^64 := by decide
  have idx : (BitVec.ofNat 64 (32*i)).toNat = 32*i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [slot, BitVec.toNat_add_of_lt (by omega), idx]

theorem Layout.unchanged (h : Layout s n) (out : Outcome s u n) :
    u.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
  rcases out with ⟨_,_,mem⟩ | ⟨i,hi,_,_,_,mem⟩
  · exact mem _
  have lo := h.before
  have e := h.entries
  have r := h.room
  have small : MEMORY_BYTES < 2^64 := by decide
  have old := h.slot_bound hi
  have d : (24 : Word).toNat = 24 := rfl
  have sep (p : Word) (lower : (s.getReg .x16).toNat ≤ p.toNat)
      (up : p.toNat ≤ (s.getReg .x8).toNat) : s.getReg .x4 ≠ p + 24 := by
    intro he
    have he' := congrArg BitVec.toNat he
    rw [BitVec.toNat_add_of_lt (by omega)] at he'
    omega
  rw [mem, if_neg (sep _ (by omega) le_rfl), if_neg (sep _ (by omega) (by omega))]

structure Exit (s t : MachineState) (n : Nat) (base : Word) : Prop where
  pc : t.pc = target base (s.getReg .x7)
  regs : RegsPreserved [.x16,.x19,.x26] s t
  cursor : t.getReg .x16 = if s.getReg .x7 = 0 then s.getReg .x8 + 32 else s.getReg .x7 - 1
  start : extractWord32 (t.getMem (s.getReg .x4)) 0 = extractWord32 (s.getMem (s.getReg .x4)) 0
  newEnd : (extractWord32 (t.getMem (s.getReg .x4)) 1).toNat = (s.getReg .x8).toNat + 32
  scan : ∃ u, Outcome s u n ∧ t.getReg .x26 = u.getReg .x26 ∧
    ∀ p, p ≠ s.getReg .x4 → t.getMem p = u.getMem p

theorem Layout.run (h : Layout s n) (block : CodeAt im base code) (pc : s.pc = base) :
    ∃ t k, Steps im s k k t ∧ k ≤ 7*n+8 ∧ Exit s t n base := by
  obtain ⟨u,t,k,steps,_,bound,pc',regs,kept,out,saved⟩ := h.frame.steps h.toReady block pc
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [saved.mem, kept .x4 (by decide), if_pos rfl, endWord, endWord,
      kept .x4 (by decide), kept .x8 (by decide), h.unchanged out]
  refine ⟨_,_,steps,bound,pc',regs,?_,?_,?_,u,out,saved.regs _ (by decide),?_⟩
  · rw [saved.cursor, kept .x7 (by decide), kept .x8 (by decide)]
  · rw [word, endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word, endWord, (WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro p ne
    rw [saved.mem, kept .x4 (by decide), if_neg ne]

end Alias29.U2752.TopTwins
