import SignPackInit
import SignPackSchedule

/-! Dispatch the valid profile to one of the four checked schedules. -/
namespace Alias29.U2752.Signer.PackPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}

abbrev first.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 104#64), r9 := (.c 0#64) }, [], []⟩, (.ite .ne (.reg .x10) (.c 0#64) (.c 0x1168#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem first : (symRun {} (words 0x626c 3) 4096 3) = some first.res := by rfl
abbrev second.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r9 := (.c 1#64) }, [], []⟩, (.ite .ne (.reg .x10) (.c 1#64) (.c 0x1164#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem second : (symRun {} (words 0x63d4 2) 4096 2) = some second.res := by rfl
abbrev third.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r9 := (.c 2#64) }, [], []⟩, (.ite .ne (.reg .x10) (.c 2#64) (.c 0x1168#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem third : (symRun {} (words 0x6538 2) 4096 2) = some third.res := by rfl

theorem firstSteps (p : s.pc = 0x626c) :
    Steps program s 3 3 (first.res.st.toState s
      (if s.getReg .x10 ≠ 0 then 0x63d4 else 0x6278)) := by
  have run := symRun_reloc first rfl (at_words 0x626c 3 (by decide) (by decide) (by decide))
    s p trivial
  have tgt : first.res.pc.eval s = if s.getReg .x10 ≠ 0 then 4456 else 4108 := by
    simp only [first.res, E.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  split_ifs at * <;> exact run

theorem secondSteps (p : s.pc = 0x63d4) :
    Steps program s 2 2 (second.res.st.toState s
      (if s.getReg .x10 ≠ 1 then 0x6538 else 0x63dc)) := by
  have run := symRun_reloc second rfl (at_words 0x63d4 2 (by decide) (by decide) (by decide))
    s p trivial
  have tgt : second.res.pc.eval s = if s.getReg .x10 ≠ 1 then 4452 else 4104 := by
    simp only [second.res, E.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  split_ifs at * <;> exact run

theorem thirdSteps (p : s.pc = 0x6538) :
    Steps program s 2 2 (third.res.st.toState s
      (if s.getReg .x10 ≠ 2 then 0x66a0 else 0x6540)) := by
  have run := symRun_reloc third rfl (at_words 0x6538 2 (by decide) (by decide) (by decide))
    s p trivial
  have tgt : third.res.pc.eval s = if s.getReg .x10 ≠ 2 then 4456 else 4104 := by
    simp only [third.res, E.eval, CmpOp.eval, bne_iff_ne]
    rfl
  rw [tgt] at run
  split_ifs at * <;> exact run

def dispatchCost (k : Fin 4) := 3 + 2 * min 2 k.val

structure Selected (s t : MachineState) (k : Fin 4) : Prop where
  pc : t.pc = entry k
  regs : RegsPreserved [.x6,.x9] s t
  width : t.getReg .x6 = 104
  mem : t.getMem = s.getMem

theorem select (k : Fin 4) (p : s.pc = 0x626c)
    (prof : s.getReg .x10 = BitVec.ofNat 64 k.val) :
    ∃ t, Steps program s (dispatchCost k) (dispatchCost k) t ∧ Selected s t k := by
  have run := firstSteps p
  let a := first.res.st.toState s 0x63d4
  let b := second.res.st.toState a 0x6538
  have ra : RegsPreserved [.x6,.x9] s a := SymState.regsPreserved rfl s _
  have rb (pc) : RegsPreserved [.x6,.x9] s (second.res.st.toState a pc) :=
    ra.trans (SymState.regsPreserved (clob := [.x6,.x9]) rfl a _) (by simp) (by simp)
  have rc (pc) : RegsPreserved [.x6,.x9] s (third.res.st.toState b pc) :=
    (rb 0x6538).trans (SymState.regsPreserved (clob := [.x6,.x9]) rfl b _) (by simp) (by simp)
  have runB := secondSteps (s := a) rfl
  have runC := thirdSteps (s := b) rfl
  rw [prof] at run
  rw [ra .x10 (by decide), prof] at runB
  rw [show b.getReg .x10 = s.getReg .x10 from rb _ .x10 (by decide), prof] at runC
  fin_cases k
  · exact ⟨_,run,rfl,SymState.regsPreserved rfl s _,rfl,rfl⟩
  · exact ⟨_,run.trans runB,rfl,rb _,rfl,rfl⟩
  · exact ⟨_,(run.trans runB).trans runC,rfl,rc _,rfl,rfl⟩
  · exact ⟨_,(run.trans runB).trans runC,rfl,rc _,rfl,rfl⟩

theorem dispatch (p : s.pc = 0x621c) (k : Fin 4)
    (prof : s.getReg .x10 = BitVec.ofNat 64 k.val) :
    ∃ t, Steps program s (1124+dispatchCost k) (1124+dispatchCost k) t ∧
      t.pc = entry k ∧ Ready t 36 ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x10 = s.getReg .x10 ∧
      t.getMem = clearedMem s := by
  have ok : (s.getReg .x10).toNat < 4 := by
    rw [prof, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact k.isLt
  obtain ⟨u,init,ep,base⟩ := prepare p ok
  obtain ⟨t,run,sel⟩ := select k ep (base.profile.trans prof)
  exact ⟨_,init.trans run,sel.pc,
    ⟨(sel.regs _ (by decide)).trans base.field, (sel.regs _ (by decide)).trans base.offset,
      (sel.regs _ (by decide)).trans base.temp, sel.width, (sel.regs _ (by decide)).trans base.limit⟩,
    (sel.regs _ (by decide)).trans base.ret,(sel.regs _ (by decide)).trans base.kept,
    (sel.regs _ (by decide)).trans base.profile, sel.mem.trans (funext base.mem)⟩

#print axioms dispatch
end Alias29.U2752.Signer.PackPrefix
