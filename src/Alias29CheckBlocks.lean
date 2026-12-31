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
abbrev b0.res : Result := eval% ((symRun {} c0 4096#64 8).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b0 : (symRun {} c0 4096#64 8) = some b0.res := Eq.refl (some b0.res)
#print axioms b0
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
abbrev b1.res : Result := eval% ((symRun {} c1 4096#64 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b1 : (symRun {} c1 4096#64 5) = some b1.res := Eq.refl (some b1.res)
#print axioms b1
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
abbrev b2.res : Result := eval% ((symRun {} c2 4096#64 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b2 : (symRun {} c2 4096#64 5) = some b2.res := Eq.refl (some b2.res)
#print axioms b2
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
abbrev b3.res : Result := eval% ((symRun {} c3 4096#64 10).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b3 : (symRun {} c3 4096#64 10) = some b3.res := Eq.refl (some b3.res)
#print axioms b3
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
abbrev b4.res : Result := eval% ((symRun {} c4 4096#64 33).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b4 : (symRun {} c4 4096#64 33) = some b4.res := Eq.refl (some b4.res)
#print axioms b4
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
abbrev b5.res : Result := eval% ((symRun {} c5 4096#64 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b5 : (symRun {} c5 4096#64 5) = some b5.res := Eq.refl (some b5.res)
#print axioms b5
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
abbrev b6.res : Result := eval% ((symRun {} c6 4096#64 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b6 : (symRun {} c6 4096#64 5) = some b6.res := Eq.refl (some b6.res)
#print axioms b6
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
abbrev b7.res : Result := eval% ((symRun {} c7 4096#64 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b7 : (symRun {} c7 4096#64 7) = some b7.res := Eq.refl (some b7.res)
#print axioms b7
theorem run7 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 64) (ho : b7.res.obligs s) :
    Steps im s 6 6 (post base 64 b7.res s) :=
  symRun_reloc b7 (by decide +kernel) (CodeAt_sub code 64 6 (by decide)) s hp ho
theorem jump7 (base : Word) (s : MachineState) :
    (post base 64 b7.res s).pc = pc base 85 := by
  change 4180#64 + (base+256#64-4096#64) = _
  rw [relocate];rfl
def c8 := window CODE_check_hmsg 70 5
abbrev b8.res : Result := eval% ((symRun {} c8 4096#64 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b8 : (symRun {} c8 4096#64 6) = some b8.res := Eq.refl (some b8.res)
#print axioms b8
theorem run8 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 70) (ho : b8.res.obligs s) :
    Steps im s 5 5 (post base 70 b8.res s) :=
  symRun_reloc b8 (by decide +kernel) (CodeAt_sub code 70 5 (by decide)) s hp ho
theorem jump8 (base : Word) (s : MachineState) :
    (post base 70 b8.res s).pc = pc base 85 := by
  change 4156#64 + (base+280#64-4096#64) = _
  rw [relocate];rfl
def c9 := window CODE_check_hmsg 75 5
abbrev b9.res : Result := eval% ((symRun {} c9 4096#64 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b9 : (symRun {} c9 4096#64 6) = some b9.res := Eq.refl (some b9.res)
#print axioms b9
theorem run9 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 75) (ho : b9.res.obligs s) :
    Steps im s 5 5 (post base 75 b9.res s) :=
  symRun_reloc b9 (by decide +kernel) (CodeAt_sub code 75 5 (by decide)) s hp ho
theorem jump9 (base : Word) (s : MachineState) :
    (post base 75 b9.res s).pc = pc base 85 := by
  change 4136#64 + (base+300#64-4096#64) = _
  rw [relocate];rfl
def c10 := window CODE_check_hmsg 80 5
abbrev b10.res : Result := eval% ((symRun {} c10 4096#64 6).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b10 : (symRun {} c10 4096#64 6) = some b10.res := Eq.refl (some b10.res)
#print axioms b10
theorem run10 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 80) (ho : b10.res.obligs s) :
    Steps im s 5 5 (post base 80 b10.res s) :=
  symRun_reloc b10 (by decide +kernel) (CodeAt_sub code 80 5 (by decide)) s hp ho
theorem jump10 (base : Word) (s : MachineState) :
    (post base 80 b10.res s).pc = pc base 85 := by
  change 4116#64 + (base+320#64-4096#64) = _
  rw [relocate];rfl
def c11 := window CODE_check_hmsg 85 6
abbrev b11.res : Result := eval% ((symRun {} c11 4096#64 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b11 : (symRun {} c11 4096#64 7) = some b11.res := Eq.refl (some b11.res)
#print axioms b11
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
abbrev b12.res : Result := eval% ((symRun {} c12 4096#64 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b12 : (symRun {} c12 4096#64 2) = some b12.res := Eq.refl (some b12.res)
#print axioms b12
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
