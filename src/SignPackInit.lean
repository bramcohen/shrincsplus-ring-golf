import SignPackClear

/-! Profile gate and clearing of the two destination strips. -/
namespace Alias29.U2752.Signer.PackPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}

abbrev gate.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r9 := (.c 4#64) }, [], []⟩, (.ite .geu (.reg .x10) (.c 4#64) (.c 0x16c0#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem gate : (symRun {} (words 0x621c 2) 4096 2) = some gate.res := by rfl
abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 0x710c8#64), r4 := (.c 0x5228#64), r5 := (.c 0x72000#64), r8 := (.c 0x720d0#64), r11 := (.c 80#64), r12 := (.c 0xb10#64) }, [], []⟩, (.c 0x1024#64), .fuel, 9, 9⟩
theorem setup : (symRun {} (words 0x6224 9) 4096 9) = some setup.res := by rfl
abbrev accum.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r11 := (.c 0x72000#64), r12 := (.c 0x720d0#64) }, [], []⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem accum : (symRun {} (words 0x6254 3) 4096 3) = some accum.res := by rfl

theorem gateSteps (p : s.pc = 0x621c) :
    Steps program s 2 2 (gate.res.st.toState s
      (if (s.getReg .x10).toNat < 4 then 0x6224 else 0x68dc)) := by
  have run := symRun_reloc gate rfl (at_words _ _ (by decide) (by decide) (by decide)) s p trivial
  have tgt : gate.res.pc.eval s =
      if (s.getReg .x10).toNat < 4 then 4104 else 5824 := by
    have d : (4#64).toNat = 4 := rfl
    simp only [gate.res, E.eval, CmpOp.eval, BitVec.ult, Bool.not_eq_true', d]
    by_cases h : (s.getReg .x10).toNat < 4 <;> simp [h]
  rw [tgt] at run
  split_ifs at * <;> exact run

theorem invalid (p : s.pc = 0x621c) (bad : 4 ≤ (s.getReg .x10).toNat) :
    ∃ t, Steps program s 2 2 t ∧ t.pc = 0x68dc ∧ RegsPreserved [.x9] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have run := gateSteps p
  rw [if_neg (by omega)] at run
  exact ⟨_,run,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

def startSig (s : MachineState) := setup.res.st.toState (gate.res.st.toState s 0x6224) 0x6248
def startAcc (s : MachineState) := accum.res.st.toState s 0x6260

theorem sigSteps (p : s.pc = 0x621c) (good : (s.getReg .x10).toNat < 4) :
    Steps program s 11 11 (startSig s) := by
  have run := gateSteps p
  rw [if_pos good] at run
  have set := symRun_reloc setup rfl (at_words _ _ (by decide) (by decide) (by decide))
    (gate.res.st.toState s 0x6224) rfl trivial
  exact run.trans set

theorem accSteps (p : s.pc = 0x6254) :
    Steps program s 3 3 (startAcc s) :=
  symRun_reloc accum rfl (at_words _ _ (by decide) (by decide) (by decide)) s p trivial

def clearedMem (s : MachineState) (a : Word) : Word :=
  if a.toNat % 8 = 0 ∧ 0x72000 ≤ a.toNat ∧ a.toNat < 0x720d0 then 0
  else if a.toNat % 8 = 0 ∧ 80 ≤ a.toNat ∧ a.toNat < 2832 then 0
  else s.getMem a

structure Base (s t : MachineState) : Prop where
  ret : t.getReg .x1 = s.getReg .x1
  kept : t.getReg .x2 = s.getReg .x2
  profile : t.getReg .x10 = s.getReg .x10
  field : t.getReg .x3 = 0x710c8
  offset : t.getReg .x4 = 21032
  temp : t.getReg .x5 = 0x72000
  limit : t.getReg .x8 = 0x720d0
  mem : ∀ a, t.getMem a = clearedMem s a

theorem prepare (p : s.pc = 0x621c) (good : (s.getReg .x10).toNat < 4) :
    ∃ t, Steps program s 1124 1124 t ∧ t.pc = 0x626c ∧ Base s t := by
  have sig : Region (startSig s) (343+1) := by
    exact ⟨by change (80 : Word).toNat % 8 = 0; decide,
      by change (80 : Word).toNat + 8*344 = (2832 : Word).toNat; decide,
      by change (2832 : Word).toNat ≤ MEMORY_BYTES; decide⟩
  obtain ⟨u,loop₁,pc₁,clear₁⟩ := sig.clear sig_at rfl
  have acc : Region (startAcc u) (25+1) :=
    ⟨by change (0x72000 : Word).toNat % 8 = 0; decide,
      by change (0x72000 : Word).toNat + 8*26 = (0x720d0 : Word).toNat; decide,
      by change (0x720d0 : Word).toNat ≤ MEMORY_BYTES; decide⟩
  obtain ⟨t,loop₂,pc₂,clear₂⟩ := acc.clear acc_at rfl
  have run := (((sigSteps p good).trans loop₁).trans (accSteps (s := u) pc₁)).trans loop₂
  have pull : RegsPreserved [.x11,.x12] u t :=
    RegsPreserved.trans (SymState.regsPreserved (clob := [.x11,.x12]) (st := accum.res.st)
      rfl u 0x6260) clear₂.regs (by simp) (by simp)
  have regs := clear₁.regs.trans (c := [.x11,.x12]) pull (by simp) (by simp)
  refine ⟨_,run,pc₂,regs .x1 (by decide),regs .x2 (by decide),regs .x10 (by decide),
    regs .x3 (by decide),regs .x4 (by decide),regs .x5 (by decide),regs .x8 (by decide),?_⟩
  intro a
  have m₁ := clear₁.mem a
  have m₂ := clear₂.mem a
  unfold reset at m₁ m₂
  change t.getMem a = if a.toNat % 8 = 0 ∧ 0x72000 ≤ a.toNat ∧ a.toNat < 0x720d0
    then 0 else u.getMem a at m₂
  rw [m₂, m₁]
  rfl

#print axioms invalid
#print axioms prepare
end Alias29.U2752.Signer.PackPrefix
