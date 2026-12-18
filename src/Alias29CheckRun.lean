import Alias29CheckModel
namespace Alias29.Images.Check
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 300000
set_option maxRecDepth 4500
set_option linter.unusedSimpArgs false
def tracked (s : MachineState) := (s.getReg .x1,s.getReg .x2,s.getReg .x3,s.getReg .x4,s.getReg .x8,s.getReg .x9,s.getReg .x17,s.getReg .x18,s.getReg .x19,s.getReg .x20,s.getReg .x21,s.getReg .x22,s.getReg .x23,s.getReg .x24,s.getReg .x25,s.getReg .x26,s.getReg .x27,s.getReg .x31)
def ResultAt (t : MachineState) : Answer → Prop
 | none => t.getReg .x10 = 0#64
 | some (m,c,y,r) => t.getReg .x10 = 1#64 ∧ t.getReg .x11=m ∧ t.getReg .x16=c ∧ t.getReg .x13=y ∧ t.getReg .x12=r
def Runs (im : Image) (s : MachineState) (n : Nat) (a : Answer) :=
 ∃ k c t, Steps im s k c t ∧ k≤c ∧ c≤n ∧ t.mem=s.mem ∧ tracked t=tracked s ∧
   t.pc=(s.getReg .x1 &&& ~~~1#64) ∧ ResultAt t a
variable {im : Image} {base : Word}
theorem Runs.before {s t : MachineState} {k c n m : Nat} {out : Answer}
    (h : Steps im s k c t) (hm : t.mem=s.mem) (hr : tracked t = tracked s) (hra: t.getReg .x1=s.getReg .x1)
    (hk : k≤c) (hc : c+n ≤ m) (f: Runs im t n out) : Runs im s m out := by
 obtain ⟨l,d,u,g,hg,hd,hm',hr',hp,ho⟩:= f
 exact ⟨_,_,_,h.trans g,Nat.add_le_add hk hg,(Nat.add_le_add_left hd _).trans hc,hm'.trans hm,hr'.trans hr,
   hp.trans (congrArg (fun x => x &&& ~~~1#64) hra),ho⟩
theorem part12 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 92) : Runs im s 2 (A12 s) := by
  exact ⟨_,_,_,ret12 code s hp,by decide,by decide,rfl,rfl,rfl,rfl⟩
theorem part11 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 85) : Runs im s 16 (A11 s) := by
  exact ⟨_,_,_,ret11 code s hp,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem part10 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 80) : Runs im s 21 (A10 s) := by
  have ho : b10.res.obligs s := by
    exact True.intro
  have hp' := jump10 base s
  rw [(flow10 base s)]
  exact Runs.before (n:=16) (run10 code s hp ho) rfl rfl rfl (by decide) (by decide) (part11 code _ hp')
theorem part9 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 75) : Runs im s 21 (A9 s) := by
  have ho : b9.res.obligs s := by
    exact True.intro
  have hp' := jump9 base s
  rw [(flow9 base s)]
  exact Runs.before (n:=16) (run9 code s hp ho) rfl rfl rfl (by decide) (by decide) (part11 code _ hp')
theorem part8 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 70) : Runs im s 21 (A8 s) := by
  have ho : b8.res.obligs s := by
    exact True.intro
  have hp' := jump8 base s
  rw [(flow8 base s)]
  exact Runs.before (n:=16) (run8 code s hp ho) rfl rfl rfl (by decide) (by decide) (part11 code _ hp')
theorem part7 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 64) : Runs im s 22 (A7 s) := by
  have ho : b7.res.obligs s := by
    exact True.intro
  have hp' := jump7 base s
  rw [(flow7 base s)]
  exact Runs.before (n:=16) (run7 code s hp ho) rfl rfl rfl (by decide) (by decide) (part11 code _ hp')
theorem part6 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 60) : Runs im s 26 (A6 s) := by
  have ho : b6.res.obligs s := by
    exact True.intro
  rcases jump6 base s with ⟨h,hp'⟩|⟨h,hp'⟩
  · rw [(flow6 base s).1 h]
    exact Runs.before (n:=21) (run6 code s hp ho) rfl rfl rfl (by decide) (by decide) (part8 code _ hp')
  · rw [(flow6 base s).2 h]
    exact Runs.before (n:=22) (run6 code s hp ho) rfl rfl rfl (by decide) (by decide) (part7 code _ hp')
theorem part5 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 56) : Runs im s 30 (A5 s) := by
  have ho : b5.res.obligs s := by
    exact True.intro
  rcases jump5 base s with ⟨h,hp'⟩|⟨h,hp'⟩
  · rw [(flow5 base s).1 h]
    exact Runs.before (n:=21) (run5 code s hp ho) rfl rfl rfl (by decide) (by decide) (part9 code _ hp')
  · rw [(flow5 base s).2 h]
    exact Runs.before (n:=26) (run5 code s hp ho) rfl rfl rfl (by decide) (by decide) (part6 code _ hp')
theorem part4 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 24) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 16776304#64) : Runs im s 86 (A4 s) := by
  have ho : b4.res.obligs s := by
    simp only [Result.obligs,b4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5,h6] <;> decide
  rcases jump4 base s with ⟨h,hp'⟩|⟨h,hp'⟩
  · rw [(flow4 base s).1 h]
    exact Runs.before (n:=21) (run4 code s hp ho) rfl rfl rfl (by decide) (by decide) (part10 code _ hp')
  · rw [(flow4 base s).2 h]
    exact Runs.before (n:=30) (run4 code s hp ho) rfl rfl rfl (by decide) (by decide) (part5 code _ hp')
theorem part3 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 15) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 16776304#64) : Runs im s 104 (A3 s) := by
  have ho : b3.res.obligs s := by
    simp only [Result.obligs,b3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5,h6] <;> decide
  rcases jump3 base s with ⟨h,hp'⟩|⟨h,hp'⟩
  · rw [(flow3 base s).1 h]
    exact Runs.before (n:=2) (run3 code s hp ho) rfl rfl rfl (by decide) (by decide) (part12 code _ hp')
  · rw [(flow3 base s).2 h]
    exact Runs.before (n:=86) (run3 code s hp ho) rfl rfl rfl (by decide) (by decide) (part4 code _ hp' h5 h6)
theorem part2 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 11) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 16776304#64) : Runs im s 108 (A2 s) := by
  have ho : b2.res.obligs s := by
    simp only [Result.obligs,b2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5,h6] <;> decide
  rcases jump2 base s with ⟨h,hp'⟩|⟨h,hp'⟩
  · rw [(flow2 base s).1 h]
    exact Runs.before (n:=2) (run2 code s hp ho) rfl rfl rfl (by decide) (by decide) (part12 code _ hp')
  · rw [(flow2 base s).2 h]
    exact Runs.before (n:=104) (run2 code s hp ho) rfl rfl rfl (by decide) (by decide) (part3 code _ hp' h5 h6)
theorem part1 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 7) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 16776304#64) : Runs im s 112 (A1 s) := by
  have ho : b1.res.obligs s := by
    simp only [Result.obligs,b1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5,h6] <;> decide
  rcases jump1 base s with ⟨h,hp'⟩|⟨h,hp'⟩
  · rw [(flow1 base s).1 h]
    exact Runs.before (n:=2) (run1 code s hp ho) rfl rfl rfl (by decide) (by decide) (part12 code _ hp')
  · rw [(flow1 base s).2 h]
    exact Runs.before (n:=108) (run1 code s hp ho) rfl rfl rfl (by decide) (by decide) (part2 code _ hp' h5 h6)
theorem part0 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 0) : Runs im s 119 (A0 s) := by
  have ho : b0.res.obligs s := by
    simp only [Result.obligs,b0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] <;> decide
  rcases jump0 base s with ⟨h,hp'⟩|⟨h,hp'⟩
  · rw [(flow0 base s).1 h]
    exact Runs.before (n:=2) (run0 code s hp ho) rfl rfl rfl (by decide) (by decide) (part12 code _ hp')
  · rw [(flow0 base s).2 h]
    exact Runs.before (n:=112) (run0 code s hp ho) rfl rfl rfl (by decide) (by decide) (part1 code _ hp' rfl rfl)
#print axioms part0
end Alias29.Images.Check
