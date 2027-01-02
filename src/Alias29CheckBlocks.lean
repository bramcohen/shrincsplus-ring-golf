import Alias29Reloc
import Alias29Sections
namespace Alias29.Images.Check
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
abbrev Here (im : Image) (base : Word) := CodeAt im base (unpack 32 94 CODE_check_hmsg)
def pc (base : Word) (n : Nat) := base + BitVec.ofNat 64 (4*n)
def post (base : Word) (i : Nat) (r : Result) (s : MachineState) :=
  r.st.toState s (r.pc.eval s + (pc base i - 4096#64))

theorem relocate (base a b : Word) :
    a + (base+b-4096#64) = base+(a+(b-4096#64)) := by
  simp only [BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
  rw [BitVec.add_comm a base]

variable {im : Image} {base : Word}
theorem branch (s : MachineState) (op : CmpOp) (x y : E) (a b : Word) :
    (E.ite op x y (.c a) (.c b)).eval s = a ∨ (E.ite op x y (.c a) (.c b)).eval s = b := by
  simp only [E.eval]
  split <;> simp
def c0 := window CODE_check_hmsg 0 7
abbrev b0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0xfffc70#64))
  let e1 : E := (.ld (.c 0x1048#64))
  let e2 : E := (.bin .srl e1 (.c 14#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0x1000#64), r6 := (.c 0xfffc70#64), r7 := e0, r14 := e2 }, [], []⟩, (.ite .geu e2 e0 (.c 0x1170#64) (.c 0x101c#64)), .branch, 7, 7⟩
theorem b0 : (symRun {} c0 4096#64 8) = some b0.res := by rfl
theorem run0 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 0) (ho : b0.res.obligs s) :
    Steps im s 7 7 (post base 0 b0.res s) :=
  symRun_reloc b0 (by decide +kernel) (CodeAt_sub code 0 7 (by decide)) s hp ho
theorem jump0 (base : Word) (s : MachineState) :
    (b0.res.pc.eval s = 4464#64 ∧ (post base 0 b0.res s).pc = pc base 92) ∨
    (b0.res.pc.eval s = 4124#64 ∧ (post base 0 b0.res s).pc = pc base 7) := by
  have h : b0.res.pc.eval s = 4464#64 ∨ b0.res.pc.eval s = 4124#64 := by
    exact branch s _ _ _ _ _
  change (_ ∧ b0.res.pc.eval s + (base+0#64-4096#64) = _) ∨
    (_ ∧ b0.res.pc.eval s + (base+0#64-4096#64) = _)
  rcases h with h|h
  · exact Or.inl ⟨h,by rw [h,relocate]; rfl⟩
  · exact Or.inr ⟨h,by rw [h,relocate]; rfl⟩
def c1 := window CODE_check_hmsg 7 4
abbrev b1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x5) (.c 80#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .srl e3 (.c 2#64))
  ⟨⟨{ RegFile.init with r7 := e1, r15 := e4 }, [], [.valid ⟨(some (.reg .x6)), 8#64⟩ 8, .valid ⟨(some (.reg .x5)), 80#64⟩ 8]⟩, (.ite .geu e4 e1 (.c 0x1154#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem b1 : (symRun {} c1 4096#64 5) = some b1.res := by rfl
theorem run1 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 7) (ho : b1.res.obligs s) :
    Steps im s 4 4 (post base 7 b1.res s) :=
  symRun_reloc b1 (by decide +kernel) (CodeAt_sub code 7 4 (by decide)) s hp ho
theorem jump1 (base : Word) (s : MachineState) :
    (b1.res.pc.eval s = 4436#64 ∧ (post base 7 b1.res s).pc = pc base 92) ∨
    (b1.res.pc.eval s = 4112#64 ∧ (post base 7 b1.res s).pc = pc base 11) := by
  have h : b1.res.pc.eval s = 4436#64 ∨ b1.res.pc.eval s = 4112#64 := by
    exact branch s _ _ _ _ _
  change (_ ∧ b1.res.pc.eval s + (base+28#64-4096#64) = _) ∨
    (_ ∧ b1.res.pc.eval s + (base+28#64-4096#64) = _)
  rcases h with h|h
  · exact Or.inl ⟨h,by rw [h,relocate]; rfl⟩
  · exact Or.inr ⟨h,by rw [h,relocate]; rfl⟩
def c2 := window CODE_check_hmsg 11 4
abbrev b2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 56#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x5) (.c 88#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .srl e3 (.c 1#64))
  ⟨⟨{ RegFile.init with r7 := e1, r16 := e4 }, [], [.valid ⟨(some (.reg .x6)), 56#64⟩ 8, .valid ⟨(some (.reg .x5)), 88#64⟩ 8]⟩, (.ite .geu e4 e1 (.c 0x1144#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem b2 : (symRun {} c2 4096#64 5) = some b2.res := by rfl
theorem run2 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 11) (ho : b2.res.obligs s) :
    Steps im s 4 4 (post base 11 b2.res s) :=
  symRun_reloc b2 (by decide +kernel) (CodeAt_sub code 11 4 (by decide)) s hp ho
theorem jump2 (base : Word) (s : MachineState) :
    (b2.res.pc.eval s = 4420#64 ∧ (post base 11 b2.res s).pc = pc base 92) ∨
    (b2.res.pc.eval s = 4112#64 ∧ (post base 11 b2.res s).pc = pc base 15) := by
  have h : b2.res.pc.eval s = 4420#64 ∨ b2.res.pc.eval s = 4112#64 := by
    exact branch s _ _ _ _ _
  change (_ ∧ b2.res.pc.eval s + (base+44#64-4096#64) = _) ∨
    (_ ∧ b2.res.pc.eval s + (base+44#64-4096#64) = _)
  rcases h with h|h
  · exact Or.inl ⟨h,by rw [h,relocate]; rfl⟩
  · exact Or.inr ⟨h,by rw [h,relocate]; rfl⟩
def c3 := window CODE_check_hmsg 15 9
abbrev b3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x6) (.c 16#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .divu (.reg .x14) e3)
  let e5 : E := (.bin .add (.reg .x6) (.c 32#64))
  let e6 : E := (.ld e5)
  let e7 : E := (.bin .mul e4 e6)
  let e8 : E := (.bin .add (.reg .x6) (.c 24#64))
  let e9 : E := (.ld e8)
  let e10 : E := (.bin .divu (.reg .x16) e9)
  let e11 : E := (.bin .add e7 e10)
  ⟨⟨{ RegFile.init with r7 := e1, r28 := e11, r29 := e10 }, [], [.valid ⟨(some (.reg .x6)), 40#64⟩ 8, .valid ⟨(some (.reg .x6)), 24#64⟩ 8, .valid ⟨(some (.reg .x6)), 32#64⟩ 8, .valid ⟨(some (.reg .x6)), 16#64⟩ 8]⟩, (.ite .geu e11 e1 (.c 0x1134#64) (.c 0x1024#64)), .branch, 9, 18⟩
theorem b3 : (symRun {} c3 4096#64 10) = some b3.res := by rfl
theorem run3 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 15) (ho : b3.res.obligs s) :
    Steps im s 9 18 (post base 15 b3.res s) :=
  symRun_reloc b3 (by decide +kernel) (CodeAt_sub code 15 9 (by decide)) s hp ho
theorem jump3 (base : Word) (s : MachineState) :
    (b3.res.pc.eval s = 4404#64 ∧ (post base 15 b3.res s).pc = pc base 92) ∨
    (b3.res.pc.eval s = 4132#64 ∧ (post base 15 b3.res s).pc = pc base 24) := by
  have h : b3.res.pc.eval s = 4404#64 ∨ b3.res.pc.eval s = 4132#64 := by
    exact branch s _ _ _ _ _
  change (_ ∧ b3.res.pc.eval s + (base+60#64-4096#64) = _) ∨
    (_ ∧ b3.res.pc.eval s + (base+60#64-4096#64) = _)
  rcases h with h|h
  · exact Or.inl ⟨h,by rw [h,relocate]; rfl⟩
  · exact Or.inr ⟨h,by rw [h,relocate]; rfl⟩
def c4 := window CODE_check_hmsg 24 32
abbrev b4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 48#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x5) (.c 64#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .divu (.reg .x28) e1)
  let e5 : E := (.bin .remu e4 (.c 29#64))
  let e6 : E := (.bin .mul e5 (.c 0xa48800#64))
  let e7 : E := (.bin .srl e3 (.c 18#64))
  let e8 : E := (.bin .and e7 (.c 127#64))
  let e9 : E := (.bin .add e6 e8)
  let e10 : E := (.bin .remu (.reg .x14) (.c 39#64))
  let e11 : E := (.bin .sll e10 (.c 7#64))
  let e12 : E := (.bin .add e9 e11)
  let e13 : E := (.bin .divu (.reg .x14) (.c 39#64))
  let e14 : E := (.bin .remu e13 (.c 135#64))
  let e15 : E := (.bin .sll e14 (.c 4#64))
  let e16 : E := (.bin .srl e3 (.c 25#64))
  let e17 : E := (.bin .and e16 (.c 15#64))
  let e18 : E := (.bin .add e15 e17)
  let e19 : E := (.bin .mul e18 (.c 0x1380#64))
  let e20 : E := (.bin .add e12 e19)
  ⟨⟨{ RegFile.init with r7 := (.c 0xd4ce200#64), r11 := (.bin .remu (.reg .x28) e1), r13 := (.bin .and (.bin .srl e3 (.c 9#64)) (.c 0x1ff#64)), r28 := e20, r29 := e19, r30 := e17 }, [], [.valid ⟨(some (.reg .x5)), 64#64⟩ 8, .valid ⟨(some (.reg .x6)), 48#64⟩ 8]⟩, (.ite .ltu e20 (.c 0xd4ce200#64) (.c 0x10e0#64) (.c 0x1080#64)), .branch, 32, 56⟩
theorem b4 : (symRun {} c4 4096#64 33) = some b4.res := by rfl
theorem run4 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 24) (ho : b4.res.obligs s) :
    Steps im s 32 56 (post base 24 b4.res s) :=
  symRun_reloc b4 (by decide +kernel) (CodeAt_sub code 24 32 (by decide)) s hp ho
theorem jump4 (base : Word) (s : MachineState) :
    (b4.res.pc.eval s = 4320#64 ∧ (post base 24 b4.res s).pc = pc base 80) ∨
    (b4.res.pc.eval s = 4224#64 ∧ (post base 24 b4.res s).pc = pc base 56) := by
  have h : b4.res.pc.eval s = 4320#64 ∨ b4.res.pc.eval s = 4224#64 := by
    exact branch s _ _ _ _ _
  change (_ ∧ b4.res.pc.eval s + (base+96#64-4096#64) = _) ∨
    (_ ∧ b4.res.pc.eval s + (base+96#64-4096#64) = _)
  rcases h with h|h
  · exact Or.inl ⟨h,by rw [h,relocate]; rfl⟩
  · exact Or.inr ⟨h,by rw [h,relocate]; rfl⟩
def c5 := window CODE_check_hmsg 56 4
abbrev b5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.reg .x28) (.reg .x7))
  ⟨⟨{ RegFile.init with r7 := (.c 0x7cec00#64), r28 := e0 }, [], []⟩, (.ite .ltu e0 (.c 0x7cec00#64) (.c 0x104c#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem b5 : (symRun {} c5 4096#64 5) = some b5.res := by rfl
theorem run5 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 56) (ho : b5.res.obligs s) :
    Steps im s 4 4 (post base 56 b5.res s) :=
  symRun_reloc b5 (by decide +kernel) (CodeAt_sub code 56 4 (by decide)) s hp ho
theorem jump5 (base : Word) (s : MachineState) :
    (b5.res.pc.eval s = 4172#64 ∧ (post base 56 b5.res s).pc = pc base 75) ∨
    (b5.res.pc.eval s = 4112#64 ∧ (post base 56 b5.res s).pc = pc base 60) := by
  have h : b5.res.pc.eval s = 4172#64 ∨ b5.res.pc.eval s = 4112#64 := by
    exact branch s _ _ _ _ _
  change (_ ∧ b5.res.pc.eval s + (base+224#64-4096#64) = _) ∨
    (_ ∧ b5.res.pc.eval s + (base+224#64-4096#64) = _)
  rcases h with h|h
  · exact Or.inl ⟨h,by rw [h,relocate]; rfl⟩
  · exact Or.inr ⟨h,by rw [h,relocate]; rfl⟩
def c6 := window CODE_check_hmsg 60 4
abbrev b6.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.reg .x28) (.reg .x7))
  ⟨⟨{ RegFile.init with r7 := (.c 0x4b12c00#64), r28 := e0 }, [], []⟩, (.ite .ltu e0 (.c 0x4b12c00#64) (.c 0x1028#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem b6 : (symRun {} c6 4096#64 5) = some b6.res := by rfl
theorem run6 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 60) (ho : b6.res.obligs s) :
    Steps im s 4 4 (post base 60 b6.res s) :=
  symRun_reloc b6 (by decide +kernel) (CodeAt_sub code 60 4 (by decide)) s hp ho
theorem jump6 (base : Word) (s : MachineState) :
    (b6.res.pc.eval s = 4136#64 ∧ (post base 60 b6.res s).pc = pc base 70) ∨
    (b6.res.pc.eval s = 4112#64 ∧ (post base 60 b6.res s).pc = pc base 64) := by
  have h : b6.res.pc.eval s = 4136#64 ∨ b6.res.pc.eval s = 4112#64 := by
    exact branch s _ _ _ _ _
  change (_ ∧ b6.res.pc.eval s + (base+240#64-4096#64) = _) ∨
    (_ ∧ b6.res.pc.eval s + (base+240#64-4096#64) = _)
  rcases h with h|h
  · exact Or.inl ⟨h,by rw [h,relocate]; rfl⟩
  · exact Or.inr ⟨h,by rw [h,relocate]; rfl⟩
def c7 := window CODE_check_hmsg 64 6
abbrev b7.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0x33c#64), r7 := (.c 32#64), r12 := (.c 0x138#64), r16 := (.c 0x3c0#64), r28 := (.bin .sub (.reg .x28) (.reg .x7)) }, [], []⟩, (.c 0x1054#64), .jump, 6, 6⟩
theorem b7 : (symRun {} c7 4096#64 7) = some b7.res := by rfl
theorem run7 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 64) (ho : b7.res.obligs s) :
    Steps im s 6 6 (post base 64 b7.res s) :=
  symRun_reloc b7 (by decide +kernel) (CodeAt_sub code 64 6 (by decide)) s hp ho
theorem jump7 (base : Word) (s : MachineState) :
    (post base 64 b7.res s).pc = pc base 85 := by
  change 4180#64 + (base+256#64-4096#64) = _
  rw [relocate];rfl
def c8 := window CODE_check_hmsg 70 5
abbrev b8.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0x334#64), r7 := (.c 0x3c0#64), r12 := (.c 0x138#64), r16 := (.c 0#64) }, [], []⟩, (.c 0x103c#64), .jump, 5, 5⟩
theorem b8 : (symRun {} c8 4096#64 6) = some b8.res := by rfl
theorem run8 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 70) (ho : b8.res.obligs s) :
    Steps im s 5 5 (post base 70 b8.res s) :=
  symRun_reloc b8 (by decide +kernel) (CodeAt_sub code 70 5 (by decide)) s hp ho
theorem jump8 (base : Word) (s : MachineState) :
    (post base 70 b8.res s).pc = pc base 85 := by
  change 4156#64 + (base+280#64-4096#64) = _
  rw [relocate];rfl
def c9 := window CODE_check_hmsg 75 5
abbrev b9.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0x334#64), r7 := (.c 32#64), r12 := (.c 0#64), r16 := (.c 0x3c0#64) }, [], []⟩, (.c 0x1028#64), .jump, 5, 5⟩
theorem b9 : (symRun {} c9 4096#64 6) = some b9.res := by rfl
theorem run9 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 75) (ho : b9.res.obligs s) :
    Steps im s 5 5 (post base 75 b9.res s) :=
  symRun_reloc b9 (by decide +kernel) (CodeAt_sub code 75 5 (by decide)) s hp ho
theorem jump9 (base : Word) (s : MachineState) :
    (post base 75 b9.res s).pc = pc base 85 := by
  change 4136#64 + (base+300#64-4096#64) = _
  rw [relocate];rfl
def c10 := window CODE_check_hmsg 80 5
abbrev b10.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0x2e9#64), r7 := (.c 0x3c0#64), r12 := (.c 0#64), r16 := (.c 0#64) }, [], []⟩, (.c 0x1014#64), .jump, 5, 5⟩
theorem b10 : (symRun {} c10 4096#64 6) = some b10.res := by rfl
theorem run10 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 80) (ho : b10.res.obligs s) :
    Steps im s 5 5 (post base 80 b10.res s) :=
  symRun_reloc b10 (by decide +kernel) (CodeAt_sub code 80 5 (by decide)) s hp ho
theorem jump10 (base : Word) (s : MachineState) :
    (post base 80 b10.res s).pc = pc base 85 := by
  change 4116#64 + (base+320#64-4096#64) = _
  rw [relocate];rfl
def c11 := window CODE_check_hmsg 85 6
abbrev b11.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .divu (.reg .x28) (.reg .x6))
  let e1 : E := (.bin .divu e0 (.reg .x7))
  let e2 : E := (.bin .remu e0 (.reg .x7))
  ⟨⟨{ RegFile.init with r10 := (.c 1#64), r12 := (.bin .add (.reg .x12) e1), r16 := (.bin .add (.reg .x16) e2), r28 := e1, r29 := e2 }, [], []⟩, (.c 0x1018#64), .endOfCode, 6, 15⟩
theorem b11 : (symRun {} c11 4096#64 7) = some b11.res := by rfl
theorem run11 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 85) (ho : b11.res.obligs s) :
    Steps im s 6 15 (post base 85 b11.res s) :=
  symRun_reloc b11 (by decide +kernel) (CodeAt_sub code 85 6 (by decide)) s hp ho
theorem ret11 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 85) :
    let t := post base 85 b11.res s
    Steps im s 7 16 (t.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hs := run11 code s hp True.intro
  let t := post base 85 b11.res s
  have hpc : t.pc = pc base 91 := by
    change 4120#64 + (base+340#64-4096#64) = _
    rw [relocate];rfl
  have ht := ShrincsGolfCandidate.S2795.Machine.Base.Steps.of_ret code 91 (by decide +kernel) t hpc
  exact hs.trans ht
def c12 := window CODE_check_hmsg 92 1
abbrev b12.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.c 0#64) }, [], []⟩, (.c 0x1004#64), .endOfCode, 1, 1⟩
theorem b12 : (symRun {} c12 4096#64 2) = some b12.res := by rfl
theorem run12 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 92) (ho : b12.res.obligs s) :
    Steps im s 1 1 (post base 92 b12.res s) :=
  symRun_reloc b12 (by decide +kernel) (CodeAt_sub code 92 1 (by decide)) s hp ho
theorem ret12 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 92) :
    let t := post base 92 b12.res s
    Steps im s 2 2 (t.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hs := run12 code s hp True.intro
  let t := post base 92 b12.res s
  have hpc : t.pc = pc base 93 := by
    change 4100#64 + (base+368#64-4096#64) = _
    rw [relocate];rfl
  have ht := ShrincsGolfCandidate.S2795.Machine.Base.Steps.of_ret code 93 (by decide +kernel) t hpc
  exact hs.trans ht
#print axioms ret11
end Alias29.Images.Check
