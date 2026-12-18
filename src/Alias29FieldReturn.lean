import Alias29FieldRun
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}

def tracked (s : MachineState) := (s.getReg .x1,s.getReg .x2,s.getReg .x3,s.getReg .x4,s.getReg .x8,s.getReg .x9,s.getReg .x10,s.getReg .x11,s.getReg .x12,s.getReg .x13,s.getReg .x18,s.getReg .x19,s.getReg .x20,s.getReg .x21,s.getReg .x22,s.getReg .x23,s.getReg .x24,s.getReg .x25,s.getReg .x26,s.getReg .x27,s.getReg .x30)
def Returned (s t : MachineState) := t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ tracked t = tracked s
theorem link {s t u : MachineState} (h : Returned t u)
    (ht : tracked t = tracked s) (hr : t.getReg .x1 = s.getReg .x1) : Returned s u :=
  ⟨h.1.trans (congrArg (fun x => x &&& ~~~1#64) hr),h.2.trans ht⟩
def suffix12 (base : Word) (s : MachineState) := st12 base s
theorem part12 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 271) (h5 : s.getReg .x5 = 4096#64) :
    Steps im s 12 12 (suffix12 base s) ∧ Returned s (suffix12 base s) := by
  have h := block12 code s hp h5
  exact ⟨h,rfl,rfl⟩
def suffix11 (base : Word) (s : MachineState) := suffix12 base (st11 base s)
theorem part11 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 255) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 2025#64) (h17 : s.getReg .x17 = 16764742#64) :
    Steps im s 28 34 (suffix11 base s) ∧ Returned s (suffix11 base s) := by
  have h := block11 code s hp h5 h6 h17
  have g := part12 code (st11 base s) (nextPC _ 0 270 (jump11 base s)) h5
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix10 (base : Word) (s : MachineState) := suffix11 base (st10 base s)
theorem part10 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 239) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 2025#64) (h17 : s.getReg .x17 = 16764742#64) :
    Steps im s 44 56 (suffix10 base s) ∧ Returned s (suffix10 base s) := by
  have h := block10 code s hp h5 h6 h17
  have g := part11 code (st10 base s) (nextPC _ 0 254 (jump10 base s)) h5 h6 h17
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix9 (base : Word) (s : MachineState) := suffix10 base (st9 base s)
theorem part9 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 220) (h5 : s.getReg .x5 = 4096#64) :
    Steps im s 63 81 (suffix9 base s) ∧ Returned s (suffix9 base s) := by
  have h := block9 code s hp h5
  have g := part10 code (st9 base s) (nextPC _ 0 238 (jump9 base s)) h5 rfl rfl
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix8 (base : Word) (s : MachineState) := suffix9 base (st8 base s)
theorem part8 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 204) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 79 103 (suffix8 base s) ∧ Returned s (suffix8 base s) := by
  have h := block8 code s hp h5 h6 h17
  have g := part9 code (st8 base s) (nextPC _ 0 219 (jump8 base s)) h5
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix7 (base : Word) (s : MachineState) := suffix8 base (st7 base s)
theorem part7 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 184) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 99 135 (suffix7 base s) ∧ Returned s (suffix7 base s) := by
  have h := block7 code s hp h5 h6 h17
  have g := part8 code (st7 base s) (nextPC _ 0 203 (jump7 base s)) h5 h6 h17
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix6 (base : Word) (s : MachineState) := suffix7 base (st6 base s)
theorem part6 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 164) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 119 167 (suffix6 base s) ∧ Returned s (suffix6 base s) := by
  have h := block6 code s hp h5 h6 h17
  have g := part7 code (st6 base s) (nextPC _ 0 183 (jump6 base s)) h5 h6 h17
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix5 (base : Word) (s : MachineState) := suffix6 base (st5 base s)
theorem part5 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 144) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 139 199 (suffix5 base s) ∧ Returned s (suffix5 base s) := by
  have h := block5 code s hp h5 h6 h17
  have g := part6 code (st5 base s) (nextPC _ 0 163 (jump5 base s)) h5 h6 h17
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix4 (base : Word) (s : MachineState) := suffix5 base (st4 base s)
theorem part4 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 124) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 1445#64) (h17 : s.getReg .x17 = 16761852#64) :
    Steps im s 159 231 (suffix4 base s) ∧ Returned s (suffix4 base s) := by
  have h := block4 code s hp h5 h6 h17
  have g := part5 code (st4 base s) (nextPC _ 0 143 (jump4 base s)) h5 h6 h17
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix3 (base : Word) (s : MachineState) := suffix4 base (st3 base s)
theorem part3 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 85) (h5 : s.getReg .x5 = 4096#64) :
    Steps im s 198 294 (suffix3 base s) ∧ Returned s (suffix3 base s) := by
  have h := block3 code s hp h5
  have g := part4 code (st3 base s) (nextPC _ 0 123 (jump3 base s)) h5 rfl rfl
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix2 (base : Word) (s : MachineState) := suffix3 base (st2 base s)
theorem part2 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 68) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 255#64) :
    Steps im s 215 314 (suffix2 base s) ∧ Returned s (suffix2 base s) := by
  have h := block2 code s hp h5 h6
  have g := part3 code (st2 base s) (nextPC _ 0 84 (jump2 base s)) h5
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix1 (base : Word) (s : MachineState) := suffix2 base (st1 base s)
theorem part1 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 52) (h5 : s.getReg .x5 = 4096#64) (h6 : s.getReg .x6 = 255#64) (h17 : s.getReg .x17 = 16760832#64) :
    Steps im s 231 336 (suffix1 base s) ∧ Returned s (suffix1 base s) := by
  have h := block1 code s hp h5 h6 h17
  have g := part2 code (st1 base s) (nextPC _ 510 67 (jump1 base s)) h5 h6
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
def suffix0 (base : Word) (s : MachineState) := suffix1 base (st0 base s)
theorem part0 (code : Here im base) (s : MachineState) (hp : s.pc = pc base 0) :
    Steps im s 283 397 (suffix0 base s) ∧ Returned s (suffix0 base s) := by
  have h := block0 code s hp
  have g := part1 code (st0 base s) (nextPC _ 0 51 (jump0 base s)) rfl rfl rfl
  exact ⟨h.trans g.1,link g.2 rfl rfl⟩
theorem sign (s : MachineState) (hp : s.pc = Sign.PC_CODE_decode_hmsg_fields) :
    Steps Sign.image s 283 397 (suffix0 Sign.PC_CODE_decode_hmsg_fields s) ∧
      Returned s (suffix0 Sign.PC_CODE_decode_hmsg_fields s) :=
  part0 Sections.sign_CODE_decode_hmsg_fields_at s hp
#print axioms sign
theorem verify (s : MachineState) (hp : s.pc = Verify.PC_CODE_decode_hmsg_fields) :
    Steps Verify.image s 283 397 (suffix0 Verify.PC_CODE_decode_hmsg_fields s) ∧
      Returned s (suffix0 Verify.PC_CODE_decode_hmsg_fields s) :=
  part0 Sections.verify_CODE_decode_hmsg_fields_at s hp
#print axioms verify
end Alias29.Images.Fields
