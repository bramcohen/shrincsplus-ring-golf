import Alias29Live
namespace Alias29.Images.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 70000
set_option maxRecDepth 3200
def salt (s : MachineState) : Fields.Mem := fun a =>
  if a = 4200 then saltHi (s.getReg .x8) (s.getReg .x9) (s.getReg .x18) else
  if a = 4192 then saltLo (s.getReg .x8) (s.getReg .x18) else s.mem a

def inject (m : Fields.Mem) (l r : Word) : Fields.Mem := fun a =>
  if a = 4248 then r else if a = 4240 then l else m a
def saved (s : MachineState) (row : Word) :=
  if (row >>> (8 : Nat)) == 0#64 then inject (salt s) (s.getMem 5024) (s.getMem 5032)
  else inject (salt s) (s.getMem 5008) (s.getMem 5016)

theorem salt6 (s : MachineState) : (st6 s).mem = salt s := rfl
theorem writes9 (s : MachineState) :
    (st9 s).mem = inject s.mem (s.getReg .x6) (s.getReg .x7) := rfl

def stable (s : MachineState) := (s.getReg .x2,s.getReg .x8,s.getReg .x9,s.getReg .x19,
  s.getReg .x20,s.getReg .x21,s.getReg .x22,s.getReg .x23)

def Prepared (s t : MachineState) :=
  t.pc = Sign.PC_CODE_decode_hmsg_fields ∧ t.getReg .x1 = 5056#64 ∧
  t.getReg .x16 = s.getReg .x16 ∧ t.getReg .x13 = s.getReg .x13 ∧
  t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x18 = s.getReg .x18 ∧
  t.getReg .x24 = s.getReg .x12 ∧ t.getReg .x25 = s.getReg .x13 ∧
  stable t = stable s ∧ t.mem = saved s (s.getReg .x12)

theorem prep (s : MachineState) (hp : s.pc = 4956#64) (h21 : s.getReg .x21 = 4992#64) :
    ∃ j t, Steps Sign.image s j j t ∧ j ≤ 23 ∧ Prepared s t := by
  have h6 := run6 s hp True.intro
  have hpc : (st6 s).pc = if (s.getReg .x12 >>> (8 : Nat)) == 0#64 then 5008#64 else 5020#64 := by
    change (if !((s.getReg .x12 >>> (8 : Nat)) == 0#64) then 5020#64 else 5008#64) = _
    cases (s.getReg .x12 >>> (8 : Nat)) == 0#64 <;> rfl
  have hp21 : (st6 s).getReg .x21 = 4992#64 := h21
  by_cases lo : (s.getReg .x12 >>> (8 : Nat)) == 0#64
  · rw [if_pos lo] at hpc
    have h7 := run7 (st6 s) hpc (by
      simp only [Result.obligs,b7.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hp21]
      decide)
    have h9 := run9 (st7 (st6 s)) rfl True.intro
    refine ⟨_,_,(h6.trans h7).trans h9,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    have l : (st7 (st6 s)).getReg .x6 = (st6 s).getMem ((st6 s).getReg .x21 + 32) := rfl
    have r : (st7 (st6 s)).getReg .x7 = (st6 s).getMem ((st6 s).getReg .x21 + 40) := rfl
    rw [writes9,l,r,hp21,saved,if_pos lo]
    rfl
  · rw [if_neg lo] at hpc
    have h8 := run8 (st6 s) hpc (by
      simp only [Result.obligs,b8.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hp21]
      decide)
    have h9 := run9 (st8 (st6 s)) rfl True.intro
    refine ⟨_,_,(h6.trans h8).trans h9,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    have l : (st8 (st6 s)).getReg .x6 = (st6 s).getMem ((st6 s).getReg .x21 + 16) := rfl
    have r : (st8 (st6 s)).getReg .x7 = (st6 s).getMem ((st6 s).getReg .x21 + 24) := rfl
    rw [writes9,l,r,hp21,saved,if_neg lo]
    rfl
#print axioms prep
end Alias29.Images.Caller
