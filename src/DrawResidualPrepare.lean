import DrawResidualSteps

/-! The low product and subtraction cost 17 ordinary cycles. One more
instruction saves the estimate in the now dead low product register.
A subsequent quotient increment can then double as the reduction flag. -/

namespace Alias29.U2752.DrawResidual.Registers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw

variable (r : Registers) {im : Image} {s : MachineState} {l : ℕ}

def residue (s : MachineState) := r.first.finish (r.total s)
def prepared (s : MachineState) := execInstrBr (r.residue s) (.ADDI r.a r.q 0)

structure Code (im : Image) (s : MachineState) : Prop where
  mul : r.Product im s
  sub : r.first.Code im (r.total s)
  save : fetch im (r.residue s) = some (.base (.ADDI r.a r.q 0))

theorem compute (hl : l < 4) (x : BitVec 144)
    (hx : r.input s = x.toNat % 2^128) (hq : s.getReg r.q = estimate l x)
    (hn : r.modulus s = newNX l) (mul : r.Product im s) (sub : r.first.Code im (r.total s)) :
    let t := r.residue s
    Steps im s 8 17 t ∧ t.pc = s.pc + 32 ∧
    r.input t = x.toNat - (estimate l x).toNat * newNX l ∧
    (∀ p, t.getMem p = s.getMem p) ∧
    ∀ i, i ∉ [r.lo, r.hi, r.a, r.b, r.tmp] → t.getReg i = s.getReg i := by
  obtain ⟨steps, pc, prod, mem, regs⟩ := r.multiply mul
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨_, _, _, _, la, lb, lt, _⟩, ⟨_, _, _, ha, hb, ht, _⟩, _⟩ := nd
  have saved : r.input (r.total s) = x.toNat % 2^128 := by
    rw [input, regs _ ha hb ht, regs _ la lb lt]
    exact hx
  rw [hq, hn] at prod
  obtain ⟨eq, small, _⟩ := residual hl x
  obtain ⟨steps', pc', out, mem', regs'⟩ :=
    r.first.run sub (small.trans (by decide)) eq saved prod
  refine ⟨steps.trans steps', ?_, out, fun p => (mem' p).trans (mem p), ?_⟩
  · rw [residue, pc', pc, BitVec.add_assoc]
    rfl
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨il, ih, ia, ib, it⟩ := hi
    exact (regs' i il ih it).trans (regs i ia ib it)

/-- Register facts at entry to a quotient correction. -/
structure Ready (l : ℕ) (x : BitVec 144) (t : MachineState) : Prop where
  q : t.getReg r.q = estimate l x
  saved : t.getReg r.a = t.getReg r.q
  n : r.modulus t = newNX l
  z : r.input t = x.toNat - (t.getReg r.q).toNat * newNX l

theorem prepare (hl : l < 4) (x : BitVec 144)
    (hx : r.input s = x.toNat % 2^128) (hq : s.getReg r.q = estimate l x)
    (hn : r.modulus s = newNX l) (code : r.Code im s) :
    let u := r.prepared s
    Steps im s 9 18 u ∧ u.pc = s.pc + 36 ∧ r.Ready l x u ∧
    (∀ p, u.getMem p = s.getMem p) ∧
    ∀ i, i ∉ [r.lo, r.hi, r.a, r.b, r.tmp] → u.getReg i = s.getReg i := by
  obtain ⟨steps, pc, out, mem, regs⟩ := r.compute hl x hx hq hn code.mul code.sub
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨_, lq, ln, lm, la, _⟩, ⟨hq', hn', hm, ha, _⟩, ⟨_, _, qa, qb, qt, _⟩,
    ⟨_, na, nb, nt, _⟩, ⟨ma, mb, mt, _⟩, ⟨_, _, az⟩, _⟩ := nd
  have keep (i : Reg) (h : i ≠ r.a) :
      (r.prepared s).getReg i = (r.residue s).getReg i := by
    simp only [prepared, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
  have unchanged (i : Reg) (h : i ∉ [r.lo, r.hi, r.a, r.b, r.tmp]) :
      (r.prepared s).getReg i = s.getReg i := by
    exact (keep i (by simp at h; tauto)).trans (regs _ h)
  have q := (unchanged r.q (by simp [Ne.symm lq, Ne.symm hq', qa, qb, qt])).trans hq
  have lastStep : Steps im (r.residue s) 1 1 (r.prepared s) :=
    .step code.save rfl (.refl _)
  refine ⟨steps.trans lastStep, ?_, ⟨q, ?_, ?_, ?_⟩, ?_, unchanged⟩
  · change (r.residue s).pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · rw [keep _ qa]
    simp only [prepared, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq az, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [modulus, unchanged r.nh (by simp [Ne.symm lm, Ne.symm hm, ma, mb, mt]),
      unchanged r.nl (by simp [Ne.symm ln, Ne.symm hn', na, nb, nt])]
    exact hn
  · rw [input, keep _ ha, keep _ la, q]
    exact out
  · intro p
    simp only [prepared, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact mem p

#print axioms compute
#print axioms prepare
end Alias29.U2752.DrawResidual.Registers
