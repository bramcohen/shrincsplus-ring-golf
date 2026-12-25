import JoinLabelSteps

/-! Encoded RV64 fixtures for label extraction. The inputs include
stored high digits above the low field. -/

namespace Uniform2752.JoinLabel.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

def r : Registers := ⟨.x5, .x6, .x7, .x8, .x9, .x10, by decide⟩

-- SLLI and SRLI by 9 or 8, then REMU, MUL, ADD, REMU.
def image (w : ℕ) : Image :=
  ⟨(if w = 119 then [0x00941293, 0x0092d293] else [0x00841293, 0x0082d293]) ++
    [0x0293f333, 0x025502b3, 0x00530333, 0x02937333], []⟩

def entry (a : BitVec 129) (m c : Word) :=
  (((initialMachine.setReg .x7 (lo a)).setReg .x8 (hi a)).setReg .x9 m).setReg .x10 c

set_option maxRecDepth 3000 in
private theorem atPC {im : Image} {s : MachineState} {i : Instruction} (pc : Word)
    (e : s.pc = pc) (ok : fetch im (initialMachine.setPC pc) = some i) :
    fetch im s = some i := by
  rw [fetch] at ok
  rw [fetch, e]
  exact ok

/-- All six fetches are discharged by the encoded image. -/
theorem decoded {w b : ℕ} (width : w = 119 ∨ w = 120) (fit : Fits b) (a : BitVec 129) :
    let s := entry a (divisor b) (weight b)
    let t := r.finish w s
    Steps (image w) s 6 15 t ∧ t.pc = 0x1018 ∧
      (t.getReg .x6).toNat = (low w a).val % b := by
  let s := entry a (divisor b) (weight b)
  have code : r.Code (image w) w s := by
    rcases width with rfl | rfl <;>
      exact ⟨atPC 0x1000 rfl rfl, atPC 0x1004 rfl rfl, atPC 0x1008 rfl rfl,
        atPC 0x100c rfl rfl, atPC 0x1010 rfl rfl, atPC 0x1014 rfl rfl⟩
  have path := r.run width fit a code rfl rfl rfl rfl
  exact ⟨path.1, path.2.1, path.2.2.1⟩

def result (w : ℕ) (x : ℕ) :=
  ((r.finish w (entry (BitVec.ofNat 129 x) 56 16)).getReg .x6).toNat

/-- The low six bits of 56 give 56. The actual label is zero.
At bit 119 the two field widths have different residues. -/
theorem boundaries :
    result 120 55 = 55 ∧ result 120 56 = 0 ∧ result 120 64 = 8 ∧
    result 120 (2^64) = 16 ∧ result 119 (2^119) = 0 ∧ result 120 (2^119) = 32 ∧
    result 120 (2^120) = 0 ∧ result 119 (2^129-1) = 31 ∧ result 120 (2^129-1) = 7 := by
  decide +kernel

-- AND x6, x7, x9 with the mask for the top root.
def rootImage : Image := ⟨[0x0093f333], []⟩

theorem root (a : BitVec 129) :
    let s := entry a 524287 0
    let t := execInstrBr s (.AND .x6 .x7 .x9)
    Steps rootImage s 1 1 t ∧ (t.getReg .x6).toNat = (low 120 a).val % 524288 := by
  have p := mask_run (im := rootImage) (s := entry a 524287 0)
    (src := .x7) (out := .x6) (mask := .x9) (d := 19) (w := 120)
    le_rfl (by decide) a (atPC 0x1000 rfl rfl) (by decide) rfl rfl
  exact ⟨p.1,p.2.2.1⟩

#print axioms decoded
#print axioms boundaries
#print axioms root
end Uniform2752.JoinLabel.Example
