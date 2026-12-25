import VerificationDrawLoads

/-! Ordinary steps for the top-64-bit estimate of `Uniform2752DrawDiv`.
The reciprocal is a register input to this contract. No image, table
address or fixed choice of scratch registers is assumed. -/

namespace Alias29.U2752.DrawSteps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw

theorem upper (lo mid hi : Word) :
    ((mid >>> (16 : ℕ)) ||| (hi <<< (48 : ℕ))) = (assemble lo mid hi).extractLsb' 80 64 := by
  ext i h
  simp only [assemble, BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
    BitVec.getElem_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  rw [if_neg (show ¬ 80 + i < 64 by omega), show 80 + i - 64 = 16 + i by omega]
  by_cases b : i < 48
  · simp [b, show 16 + i < 64 by omega]
  · simp [b, show ¬ 16 + i < 64 by omega, show 16 + i - 64 = i - 48 by omega,
      show i - 48 < 16 by omega, BitVec.getLsbD_of_ge mid (16 + i) (by omega),
      BitVec.getLsbD_eq_getElem (show i - 48 < 64 by omega)]

theorem mulHigh_eq (u v : Word) : rv64_mulhu u v = mulHigh u v := by
  exact BitVec.setWidth_ushiftRight_eq_extractLsb

structure Estimate where
  src : Loads
  tmp : Reg
  q : Reg
  coeff : Reg
  free : [tmp, q, coeff, src.lo, src.mid, src.hi, .x0].Nodup

namespace Estimate
variable (r : Estimate) {im : Image} {s : MachineState} {l : ℕ}

def left (s : MachineState) := execInstrBr s (.SLLI r.tmp r.src.hi 48)
def right (s : MachineState) := execInstrBr (r.left s) (.SRLI r.q r.src.mid 16)
def top (s : MachineState) := execInstrBr (r.right s) (.OR r.q r.q r.tmp)
def product (s : MachineState) := execInstrBr (r.top s) (.MULHU r.q r.q r.coeff)
def finish (s : MachineState) := execInstrBr (r.product s) (.SRLI r.q r.q 31)

structure Code (im : Image) (s : MachineState) : Prop where
  left : fetch im s = some (.base (.SLLI r.tmp r.src.hi 48))
  right : fetch im (r.left s) = some (.base (.SRLI r.q r.src.mid 16))
  top : fetch im (r.right s) = some (.base (.OR r.q r.q r.tmp))
  product : fetch im (r.top s) = some (.base (.MULHU r.q r.q r.coeff))
  finish : fetch im (r.product s) = some (.base (.SRLI r.q r.q 31))

/-- Five instructions, including the four-cycle unsigned high multiply. -/
theorem run (code : r.Code im s) (hm : s.getReg r.coeff = reciprocal l) :
    let u := r.finish s
    Steps im s 5 8 u ∧ u.pc = s.pc + 20 ∧
    u.getReg r.q = estimate l (r.src.input s) ∧ r.src.input u = r.src.input s ∧
    (∀ p, u.getMem p = s.getMem p) ∧
    ∀ i, i ≠ r.tmp → i ≠ r.q → u.getReg i = s.getReg i := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨tq, tc, tl, tm, th, tz⟩, ⟨qc, ql, qm, qh, qz⟩, _⟩ := nd
  have saved (i : Reg) (ti : i ≠ r.tmp) (qi : i ≠ r.q) :
      (r.finish s).getReg i = s.getReg i := by
    simp only [finish, product, top, right, left, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ti),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm qi)]
  refine ⟨.step code.left rfl (.step code.right rfl (.step code.top rfl
    (.step code.product rfl (.step code.finish rfl (.refl _))))), ?_, ?_, ?_, ?_, saved⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  · simp only [finish, product, top, right, left, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ tm, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm tq),
      MachineState.getReg_setReg_ne _ _ _ _ qc, MachineState.getReg_setReg_ne _ _ _ _ tc,
      MachineState.getReg_setReg_eq qz, MachineState.getReg_setReg_eq tz, hm]
    rw [mulHigh_eq]
    unfold estimate Loads.input
    rw [← upper]
    rfl
  · rw [Loads.input, saved _ (Ne.symm tl) (Ne.symm ql), saved _ (Ne.symm tm) (Ne.symm qm),
      saved _ (Ne.symm th) (Ne.symm qh)]
    rfl
  · intro p
    simp only [finish, product, top, right, left, execInstrBr,
      MachineState.getMem_setPC, MachineState.getMem_setReg]

def after (s : MachineState) := r.finish (r.src.finish s)

/-- Composition starting immediately after HASH. The argument check
supplies all three load checks. The quotient interval includes the
rejected tail of the 144-bit input space. -/
theorem from_hash {a : BitVec 256} (hl : l < 4) (hv : hashArgumentsValid s = true)
    (hm : s.getReg r.coeff = reciprocal l)
    (hload : r.src.Code im (writeHash s a))
    (hest : r.Code im (r.src.finish (writeHash s a))) :
    let u := r.after (writeHash s a)
    let x := read a
    let q := (u.getReg r.q).toNat
    Steps im (writeHash s a) 8 11 u ∧ u.pc = (writeHash s a).pc + 32 ∧
    r.src.input u = x ∧ u.getReg r.q = estimate l x ∧
    q ≤ x.toNat / newNX l ∧ x.toNat / newNX l ≤ q + 1 ∧
    (∀ p, u.getMem p = (writeHash s a).getMem p) ∧
    ∀ i, i ∉ [r.src.lo, r.src.mid, r.src.hi, r.tmp, r.q] → u.getReg i = s.getReg i := by
  obtain ⟨load, pc, inp, mem, regs⟩ := r.src.run hv hload
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨_, _, ⟨cl, cm, ch, _⟩, _⟩ := nd
  have coeff := (regs r.coeff (by simp [cl,cm,ch])).trans hm
  obtain ⟨steps, pc', val, saved, mem', regs'⟩ := r.run hest coeff
  rw [inp] at val saved
  dsimp only [after]
  refine ⟨load.trans steps, ?_, saved, val, ?_, ?_, fun p => (mem' p).trans (mem p), ?_⟩
  · rw [pc', pc, BitVec.add_assoc]
    rfl
  · rw [val]; exact (estimate_bounds hl _).1
  · rw [val]; exact (estimate_bounds hl _).2
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨i1, i2, i3, i4, i5⟩ := hi
    exact (regs' i i4 i5).trans (regs i (by simp [i1,i2,i3]))
end Estimate

#print axioms upper
#print axioms mulHigh_eq
#print axioms Estimate.run
#print axioms Estimate.from_hash
end Alias29.U2752.DrawSteps
