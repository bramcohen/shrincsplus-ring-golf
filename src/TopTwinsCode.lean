import Images2752
import WordMem

/-! HT3 code from twins through the final branch after saved.
Both images use this window and the same relative jump targets. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

/-- Start at the twins test after storing a fresh entry. -/
def code : List (BitVec 32) := (Keygen.Image2752.treeWords.drop 283).take 17

theorem keygen : CodeAt (images2752.image .keygen) 0x15b4 code :=
  CodeAt.sub Keygen.Image2752.tree_at 283 17 (by decide)

theorem signer : CodeAt (images2752.image .sign) 0x5c74 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev test.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (.reg .x16) (.reg .x8) (.c 0x102c#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem test : (symRun {} (code.take 1) 4096 1) = some test.res := by rfl
abbrev low.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x16))
  ⟨⟨{ RegFile.init with r19 := e0 }, [], [.valid ⟨(some (.reg .x16)), 0#64⟩ 8]⟩, (.ite .ne e0 (.reg .x13) (.c 0x1020#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem low : (symRun {} ((code.drop 1).take 2) 4096 2) = some low.res := by rfl
abbrev high.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x16) (.c 8#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r19 := e1 }, [], [.valid ⟨(some (.reg .x16)), 8#64⟩ 8]⟩, (.ite .ne e1 (.reg .x15) (.c 0x1018#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem high : (symRun {} ((code.drop 3).take 2) 4096 2) = some high.res := by rfl
abbrev mark.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r26 := (.c 1#64) }, [(⟨(some (.reg .x8)), 24#64⟩, (.bin (.st .w 4) (.ld (.bin .add (.reg .x8) (.c 24#64))) (.c 1#64))), (⟨(some (.reg .x16)), 24#64⟩, (.bin (.st .w 4) (.ld (.bin .add (.reg .x16) (.c 24#64))) (.c 1#64)))], [.ne ⟨(some (.reg .x8)), 24#64⟩ ⟨(some (.reg .x16)), 24#64⟩, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 28#64⟩ 4, .align8 (.reg .x16), .valid ⟨(some (.reg .x16)), 28#64⟩ 4]⟩, (.c 0x1018#64), .jump, 4, 4⟩
theorem mark : (symRun {noAlias := true} ((code.drop 5).take 4) 4096 4) = some mark.res := by rfl
abbrev older.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r16 := (.bin .add (.reg .x16) (.c 32#64)) }, [], []⟩, (.c 0xfdc#64), .jump, 2, 2⟩
theorem older : (symRun {} ((code.drop 9).take 2) 4096 2) = some older.res := by rfl
abbrev save.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x8) (.c 32#64))
  ⟨⟨{ RegFile.init with r16 := e0 }, [(⟨(some (.reg .x4)), 0#64⟩, (.bin (.st .w 4) (.ld (.reg .x4)) e0))], [.align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 4#64⟩ 4]⟩, (.ite .eq (.reg .x7) (.c 0#64) (.c 0xde4#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem save : (symRun {} ((code.drop 11).take 3) 4096 3) = some save.res := by rfl
abbrev again.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x7) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r16 := e0 }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0xd90#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem again : (symRun {} ((code.drop 14).take 2) 4096 2) = some again.res := by rfl
abbrev jump.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0x10ac#64), .jump, 1, 1⟩
theorem jump : (symRun {} ((code.drop 16).take 1) 4096 1) = some jump.res := by rfl

structure Ready (s : MachineState) (n : Nat) : Prop where
  aligned : (s.getReg .x16).toNat % 8 = 0
  entries : (s.getReg .x16).toNat + 32*n = (s.getReg .x8).toNat
  room : (s.getReg .x8).toNat + 32 ≤ MEMORY_BYTES

variable {s t u : MachineState} {im : Image} {base : Word} {n : Nat}

theorem valid (p : Word) (align : p.toNat%8=0) (bound : p.toNat+32 ≤ MEMORY_BYTES)
    (d : Word) (w : Nat) (fits : d.toNat+w ≤ 32) (aligned : d.toNat%w=0)
    (width : w=4 ∨ w=8) : accessValid (p+d) w = true := by
  have small : MEMORY_BYTES < 2^64 := by decide
  rw [accessValid,rangeValid,BitVec.toNat_add_of_lt (by omega),Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq]
  rcases width with rfl | rfl <;> constructor <;> omega

theorem Ready.ne (h : Ready s (n+1)) : s.getReg .x16 ≠ s.getReg .x8 := by
  intro e
  have eq := h.entries
  rw [e] at eq
  omega

theorem Ready.alignedEnd (h : Ready s n) : (s.getReg .x8).toNat % 8 = 0 := by
  obtain ⟨a,e,_⟩ := h
  omega

theorem Ready.bound (h : Ready s n) : (s.getReg .x16).toNat + 32 ≤ MEMORY_BYTES := by
  obtain ⟨_,e,r⟩ := h
  omega

theorem Ready.validLow (h : Ready s n) : low.res.obligs s := by
  exact valid _ h.aligned h.bound 0 8 (by decide) (by decide) (by decide)

theorem Ready.validHigh (h : Ready s n) : high.res.obligs s := by
  exact valid _ h.aligned h.bound 8 8 (by decide) (by decide) (by decide)

theorem Ready.validMark (h : Ready s (n+1)) : mark.res.obligs s := by
  have sep : s.getReg .x8 + 24 ≠ s.getReg .x16 + 24 :=
    fun e => h.ne ((BitVec.add_left_inj _).mp e.symm)
  refine ⟨sep, h.alignedEnd, valid _ h.alignedEnd h.room 28 4 ?_ ?_ ?_,
    h.aligned, valid _ h.aligned h.bound 28 4 ?_ ?_ ?_⟩ <;> decide

/-- Only the first eleven instructions are needed for the twin loop.
The owner and lower trees change the subsequent dispatch targets. -/
abbrev ScanAt (im : Image) (base : Word) := CodeAt im base (code.take 11)

theorem scanAt (block : CodeAt im base code) : ScanAt im base := by
  have h := CodeAt.sub block 0 11 (by decide)
  rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl, BitVec.add_zero] at h
  exact h

theorem testSteps_shared (block : ScanAt im base) (pc : s.pc = base) :
    Steps im s 1 1 (test.res.st.toState s
      (base + if s.getReg .x16 = s.getReg .x8 then 44 else 4)) := by
  have run := symRun_reloc test rfl (CodeAt.sub block 0 1 (by decide)) s
    (pc.trans (BitVec.add_zero _).symm) trivial
  have tgt : test.res.pc.eval s = if s.getReg .x16 = s.getReg .x8 then 4140 else 4100 := by
    simp only [E.eval, CmpOp.eval, beq_iff_eq]
    rfl
  rw [tgt] at run
  by_cases e : s.getReg .x16 = s.getReg .x8
  · rw [if_pos e, bv_reloc_off _ _ _ 44 (by decide)] at run
    rw [if_pos e]
    exact run
  · rw [if_neg e, bv_reloc_off _ _ _ 4 (by decide)] at run
    rw [if_neg e]
    exact run

theorem testSteps (block : CodeAt im base code) (pc : s.pc = base) :
    Steps im s 1 1 (test.res.st.toState s
      (base + if s.getReg .x16 = s.getReg .x8 then 44 else 4)) :=
  testSteps_shared (scanAt block) pc

theorem Ready.lowSteps_shared (h : Ready s n) (block : ScanAt im base) (pc : s.pc = base+4) :
    Steps im s 2 2 (low.res.st.toState s
      (base + if s.getMem (s.getReg .x16) ≠ s.getReg .x13 then 36 else 12)) := by
  have run := symRun_reloc low rfl (CodeAt.sub block 1 2 (by decide)) s pc h.validLow
  have tgt : low.res.pc.eval s = if s.getMem (s.getReg .x16) ≠ s.getReg .x13 then 4128 else 4104 := by
    simp only [E.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  by_cases e : s.getMem (s.getReg .x16) ≠ s.getReg .x13
  · rw [if_pos e, bv_reloc_off _ _ _ 36 (by decide)] at run
    rw [if_pos e]
    exact run
  · rw [if_neg e, bv_reloc_off _ _ _ 12 (by decide)] at run
    rw [if_neg e]
    exact run

theorem Ready.lowSteps (h : Ready s n) (block : CodeAt im base code) (pc : s.pc = base+4) :
    Steps im s 2 2 (low.res.st.toState s
      (base + if s.getMem (s.getReg .x16) ≠ s.getReg .x13 then 36 else 12)) :=
  h.lowSteps_shared (scanAt block) pc

theorem Ready.highSteps_shared (h : Ready s n) (block : ScanAt im base) (pc : s.pc = base+12) :
    Steps im s 2 2 (high.res.st.toState s
      (base + if s.getMem (s.getReg .x16 + 8) ≠ s.getReg .x15 then 36 else 20)) := by
  have run := symRun_reloc high rfl (CodeAt.sub block 3 2 (by decide)) s pc h.validHigh
  have tgt : high.res.pc.eval s =
      if s.getMem (s.getReg .x16 + 8) ≠ s.getReg .x15 then 4120 else 4104 := by
    simp only [E.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  by_cases e : s.getMem (s.getReg .x16 + 8) ≠ s.getReg .x15
  · rw [if_pos e, bv_reloc_off _ _ _ 36 (by decide)] at run
    rw [if_pos e]
    exact run
  · rw [if_neg e, bv_reloc_off _ _ _ 20 (by decide)] at run
    rw [if_neg e]
    exact run

theorem Ready.highSteps (h : Ready s n) (block : CodeAt im base code) (pc : s.pc = base+12) :
    Steps im s 2 2 (high.res.st.toState s
      (base + if s.getMem (s.getReg .x16 + 8) ≠ s.getReg .x15 then 36 else 20)) :=
  h.highSteps_shared (scanAt block) pc

theorem Ready.markSteps_shared (h : Ready s (n+1)) (block : ScanAt im base) (pc : s.pc = base+20) :
    Steps im s 4 4 (mark.res.st.toState s (base+44)) := by
  have run := symRun_reloc mark rfl (CodeAt.sub block 5 4 (by decide)) s pc h.validMark
  rw [bv_reloc_off _ _ _ 44 (by simp [E.eval])] at run
  exact run

theorem Ready.markSteps (h : Ready s (n+1)) (block : CodeAt im base code) (pc : s.pc = base+20) :
    Steps im s 4 4 (mark.res.st.toState s (base+44)) :=
  h.markSteps_shared (scanAt block) pc

private theorem olderAt (block : ScanAt im base) :
    CodeAt im (base + 36) ((code.drop 9).take 2) := by
  have sub := CodeAt.sub block 9 2 (by decide)
  rw [List.drop_take, List.take_take] at sub
  exact sub

private theorem olderIndependent : allPcIndep ((code.drop 9).take 2) = true := rfl

private theorem evalConst (s : MachineState) (v : Word) :
    E.eval s (.c v) = v := by simp only [E.eval]

private theorem olderOffset (base : Word) :
    0xfdc#64 + ((base + 36) - 0x1000#64) = base :=
  (bv_reloc_off base 36 0xfdc#64 0#64 (by rfl)).trans (BitVec.add_zero base)

private theorem olderTarget (s : MachineState) (base : Word) :
    older.res.pc.eval s + ((base + 36) - 0x1000#64) = base :=
  (congrArg (fun x : Word => x + ((base + 36) - 0x1000#64))
    (evalConst s 0xfdc#64)).trans (olderOffset base)

theorem olderSteps_shared (block : ScanAt im base) (pc : s.pc = base+36) :
    Steps im s 2 2 (older.res.st.toState s base) := by
  have run := symRun_reloc older olderIndependent (olderAt block) s pc trivial
  exact Eq.mp (congrArg (fun dest => Steps im s 2 2 (older.res.st.toState s dest))
    (olderTarget s base)) run

theorem olderSteps (block : CodeAt im base code) (pc : s.pc = base+36) :
    Steps im s 2 2 (older.res.st.toState s base) :=
  olderSteps_shared (scanAt block) pc

#print axioms olderSteps_shared
#print axioms keygen
#print axioms signer
#print axioms Ready.markSteps
end Alias29.U2752.TopTwins
