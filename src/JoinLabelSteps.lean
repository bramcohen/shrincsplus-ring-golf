import JoinLabelWords

/-! Local instruction proofs for the join label. The two input words
and constants are supplied in registers. The general route uses shifts
to discard the high digit, two REMUs, one MUL and an ADD. The mask
route for a power of two takes a preloaded mask. -/

namespace Uniform2752.JoinLabel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

structure Registers where
  tmp : Reg
  out : Reg
  lower : Reg
  upper : Reg
  modulus : Reg
  factor : Reg
  free : [tmp, out, lower, upper, modulus, factor, .x0].Nodup

namespace Registers
variable (r : Registers) {im : Image} {s : MachineState} {w b n : ℕ}

def left (w : ℕ) (s : MachineState) := execInstrBr s (.SLLI r.tmp r.upper (shift w))
def right (w : ℕ) (s : MachineState) := execInstrBr (r.left w s) (.SRLI r.tmp r.tmp (shift w))
def partialLo (w : ℕ) (s : MachineState) := execInstrBr (r.right w s) (.REMU r.out r.lower r.modulus)
def partialHi (w : ℕ) (s : MachineState) := execInstrBr (r.partialLo w s) (.MUL r.tmp r.factor r.tmp)
def sum (w : ℕ) (s : MachineState) := execInstrBr (r.partialHi w s) (.ADD r.out r.out r.tmp)
def finish (w : ℕ) (s : MachineState) := execInstrBr (r.sum w s) (.REMU r.out r.out r.modulus)

structure Code (im : Image) (w : ℕ) (s : MachineState) : Prop where
  left : fetch im s = some (.base (.SLLI r.tmp r.upper (shift w)))
  right : fetch im (r.left w s) = some (.base (.SRLI r.tmp r.tmp (shift w)))
  partialLo : fetch im (r.right w s) = some (.base (.REMU r.out r.lower r.modulus))
  partialHi : fetch im (r.partialLo w s) = some (.base (.MUL r.tmp r.factor r.tmp))
  sum : fetch im (r.partialHi w s) = some (.base (.ADD r.out r.out r.tmp))
  finish : fetch im (r.sum w s) = some (.base (.REMU r.out r.out r.modulus))

theorem run (width : w = 119 ∨ w = 120) (fit : Fits b) (node : BitVec n)
    (code : r.Code im w s)
    (x : s.getReg r.lower = lo node) (y : s.getReg r.upper = hi node)
    (d : s.getReg r.modulus = divisor b) (f : s.getReg r.factor = weight b) :
    let t := r.finish w s
    Steps im s 6 15 t ∧ t.pc = s.pc + 24 ∧
    (t.getReg r.out).toNat = (low w node).val % b ∧
    (∀ p, t.getMem p = s.getMem p) ∧
    ∀ i, i ≠ r.tmp → i ≠ r.out → t.getReg i = s.getReg i := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨to', tl, _, td, tf, tz⟩, ⟨_, _, od, of', oz⟩, _⟩ := nd
  refine ⟨.step code.left rfl (.step code.right rfl (.step code.partialLo rfl
    (.step code.partialHi rfl (.step code.sum rfl (.step code.finish rfl (.refl _)))))),
    ?_, ?_, ?_, ?_⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  · rw [← compute_val fit width node]
    simp only [finish, sum, partialHi, partialLo, right, left, execInstrBr,
      MachineState.getReg_setPC, MachineState.getReg_setReg_eq tz, MachineState.getReg_setReg_eq oz,
      MachineState.getReg_setReg_ne _ _ _ _ to', MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm to'),
      MachineState.getReg_setReg_ne _ _ _ _ tl, MachineState.getReg_setReg_ne _ _ _ _ td,
      MachineState.getReg_setReg_ne _ _ _ _ tf, MachineState.getReg_setReg_ne _ _ _ _ od,
      MachineState.getReg_setReg_ne _ _ _ _ of', x, y, d, f]
    rfl
  · intro p
    simp only [finish, sum, partialHi, partialLo, right, left, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg]
  · intro i ti oi
    simp only [finish, sum, partialHi, partialLo, right, left, execInstrBr,
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ti),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm oi)]

end Registers

/-- One ordinary cycle for masking, including the modulus-one case. -/
theorem mask_run {s : MachineState} {im : Image} {out src mask : Reg}
    {n d w : ℕ} (hd : d ≤ 19) (hw : d ≤ w) (node : BitVec n)
    (code : fetch im s = some (.base (.AND out src mask))) (nz : out ≠ .x0)
    (x : s.getReg src = lo node) (m : s.getReg mask = BitVec.ofNat 64 (2^d - 1)) :
    let t := execInstrBr s (.AND out src mask)
    Steps im s 1 1 t ∧ t.pc = s.pc + 4 ∧
    (t.getReg out).toNat = (low w node).val % 2^d ∧
    (∀ p, t.getMem p = s.getMem p) ∧ ∀ i, i ≠ out → t.getReg i = s.getReg i := by
  refine ⟨.step code rfl (.refl _), rfl, ?_, ?_, ?_⟩
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq nz, x, m]
    exact masked hd hw node
  · intro p
    simp only [execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  · intro i e
    simp only [execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e)]

#print axioms Registers.run
#print axioms mask_run
end Uniform2752.JoinLabel
