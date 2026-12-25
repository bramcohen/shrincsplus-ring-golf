import DrawResidualWords

/-! Local RV64 steps for forming the residual. `Minus` is reused for
the final reduction. The operands and instruction fetches are explicit. -/

namespace Alias29.U2752.DrawResidual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw

variable {im : Image} {s : MachineState}

structure Minus where
  lo : Reg
  hi : Reg
  a : Reg
  b : Reg
  tmp : Reg
  free : [lo, hi, a, b, tmp, .x0].Nodup

namespace Minus
variable (r : Minus)

def flag (s : MachineState) := execInstrBr s (.SLTU r.tmp r.lo r.a)
def low (s : MachineState) := execInstrBr (r.flag s) (.SUB r.lo r.lo r.a)
def high (s : MachineState) := execInstrBr (r.low s) (.SUB r.hi r.hi r.b)
def finish (s : MachineState) := execInstrBr (r.high s) (.SUB r.hi r.hi r.tmp)

structure Code (im : Image) (s : MachineState) : Prop where
  flag : fetch im s = some (.base (.SLTU r.tmp r.lo r.a))
  low : fetch im (r.flag s) = some (.base (.SUB r.lo r.lo r.a))
  high : fetch im (r.low s) = some (.base (.SUB r.hi r.hi r.b))
  finish : fetch im (r.high s) = some (.base (.SUB r.hi r.hi r.tmp))

theorem run (code : r.Code im s) {x y m : ℕ} (small : m < 2^128) (e : x = y + m)
    (hx : words (s.getReg r.hi) (s.getReg r.lo) = x % 2^128)
    (hy : words (s.getReg r.b) (s.getReg r.a) = y % 2^128) :
    let u := r.finish s
    Steps im s 4 4 u ∧ u.pc = s.pc + 16 ∧ words (u.getReg r.hi) (u.getReg r.lo) = m ∧
    (∀ p, u.getMem p = s.getMem p) ∧
    ∀ i, i ≠ r.lo → i ≠ r.hi → i ≠ r.tmp → u.getReg i = s.getReg i := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨lh, _, lb, lt, lz⟩, ⟨_, _, ht, hz⟩, ⟨_, at', _⟩, ⟨bt, _⟩, tz, _⟩ := nd
  refine ⟨.step code.flag rfl (.step code.low rfl (.step code.high rfl
    (.step code.finish rfl (.refl _)))), ?_, ?_, ?_, ?_⟩
  · change s.pc + 4 + 4 + 4 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  · simp only [finish, high, low, flag, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ lh, MachineState.getReg_setReg_ne _ _ _ _ lb,
      MachineState.getReg_setReg_ne _ _ _ _ lt, MachineState.getReg_setReg_ne _ _ _ _ ht,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm lh), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm lt),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ht), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm at'),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm bt), MachineState.getReg_setReg_eq lz,
      MachineState.getReg_setReg_eq hz, MachineState.getReg_setReg_eq tz]
    exact sub_exact small e hx hy
  · intro p
    simp only [finish, high, low, flag, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  · intro i il ih it
    simp only [finish, high, low, flag, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm il), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ih),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm it)]
end Minus

structure Registers where
  lo : Reg
  hi : Reg
  q : Reg
  nl : Reg
  nh : Reg
  a : Reg
  b : Reg
  tmp : Reg
  free : [lo, hi, q, nl, nh, a, b, tmp, .x0].Nodup

namespace Registers
variable (r : Registers)

def input (s : MachineState) := words (s.getReg r.hi) (s.getReg r.lo)
def modulus (s : MachineState) := words (s.getReg r.nh) (s.getReg r.nl)

def first : Minus := ⟨r.lo, r.hi, r.a, r.b, r.tmp, r.free.sublist (by
  repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact .slnil)⟩
def last : Minus := ⟨r.lo, r.hi, r.nl, r.nh, r.tmp, r.free.sublist (by
  repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact .slnil)⟩

def low (s : MachineState) := execInstrBr s (.MUL r.a r.q r.nl)
def high (s : MachineState) := execInstrBr (r.low s) (.MULHU r.b r.q r.nl)
def cross (s : MachineState) := execInstrBr (r.high s) (.MUL r.tmp r.q r.nh)
def total (s : MachineState) := execInstrBr (r.cross s) (.ADD r.b r.b r.tmp)

structure Product (im : Image) (s : MachineState) : Prop where
  low : fetch im s = some (.base (.MUL r.a r.q r.nl))
  high : fetch im (r.low s) = some (.base (.MULHU r.b r.q r.nl))
  cross : fetch im (r.high s) = some (.base (.MUL r.tmp r.q r.nh))
  total : fetch im (r.cross s) = some (.base (.ADD r.b r.b r.tmp))

theorem multiply (code : r.Product im s) :
    let u := r.total s
    Steps im s 4 13 u ∧ u.pc = s.pc + 16 ∧
    words (u.getReg r.b) (u.getReg r.a) = (s.getReg r.q).toNat * r.modulus s % 2^128 ∧
    (∀ p, u.getMem p = s.getMem p) ∧
    ∀ i, i ≠ r.a → i ≠ r.b → i ≠ r.tmp → u.getReg i = s.getReg i := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨_, _, ⟨_, _, qa, qb, _⟩, ⟨_, la, _⟩, ⟨ha, hb, _⟩,
    ⟨ab, at', az⟩, ⟨bt, bz⟩, tz, _⟩ := nd
  refine ⟨.step code.low rfl (.step code.high rfl (.step code.cross rfl
    (.step code.total rfl (.refl _)))), ?_, ?_, ?_, ?_⟩
  · change s.pc + 4 + 4 + 4 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  · simp only [total, cross, high, low, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm qa), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm qb),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm la), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ha),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hb), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ab),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm at'), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm bt),
      MachineState.getReg_setReg_eq az, MachineState.getReg_setReg_eq bz, MachineState.getReg_setReg_eq tz]
    exact product_words _ _ _
  · intro p
    simp only [total, cross, high, low, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
  · intro i ia ib it
    simp only [total, cross, high, low, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ia), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ib),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm it)]

end Registers

#print axioms Minus.run
#print axioms Registers.multiply
end Alias29.U2752.DrawResidual
