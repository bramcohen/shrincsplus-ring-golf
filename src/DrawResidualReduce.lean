import DrawResidualPrepare

/-! Final reduction after quotient correction. Compare the saved estimate
with the corrected quotient. BEQ skips the borrow test and all
three subtractions when the quotient did not change. -/

namespace Alias29.U2752.DrawResidual.Registers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen (newNX)
open Uniform2752.CountScreen.Draw

variable (r : Registers) {im : Image} {s t : MachineState} {l : ℕ}

def next (s : MachineState) := s.setPC (s.pc + 4)
def cost (s : MachineState) := if s.getReg r.a = s.getReg r.q then 1 else 5
def finish (s : MachineState) :=
  if s.getReg r.a = s.getReg r.q then s.setPC (s.pc + 20)
  else r.last.finish (next s)
def output (s : MachineState) := (s.getReg r.q, BitVec.ofNat 144 (r.input s))

structure ReduceCode (im : Image) (s : MachineState) : Prop where
  branch : fetch im s = some (.base (.BEQ r.a r.q 20))
  sub : r.last.Code im (next s)

private theorem reduceSteps (code : r.ReduceCode im s)
    (n z : ℕ) (small : n < 2^128) (fit : z < 2^128)
    (hn : r.modulus s = n)
    (hz : r.input s = (if s.getReg r.a = s.getReg r.q then 0 else n) + z) :
    let u := r.finish s
    Steps im s (r.cost s) (r.cost s) u ∧ u.pc = s.pc + 20 ∧ r.input u = z ∧
    (∀ p, u.getMem p = s.getMem p) ∧
    ∀ i, i ≠ r.lo → i ≠ r.hi → i ≠ r.tmp → u.getReg i = s.getReg i := by
  unfold finish cost
  by_cases h : s.getReg r.a = s.getReg r.q
  · rw [if_pos h, Nat.zero_add] at hz
    rw [if_pos h, if_pos h]
    refine ⟨.step code.branch ?_ (.refl _), rfl, hz, fun _ => rfl, fun _ _ _ _ => rfl⟩
    change some (execInstrBr s (.BEQ r.a r.q 20)) = _
    rw [execInstrBr, h, if_pos (by simp)]
    rfl
  rw [if_neg h] at hz
  rw [if_neg h, if_neg h]
  have branch : Steps im s 1 1 (next s) := by
    refine .step code.branch ?_ (.refl _)
    change some (execInstrBr s (.BEQ r.a r.q 20)) = _
    rw [execInstrBr, if_neg (by simpa)]
    rfl
  have hx : r.input s = r.input s % 2^128 := by
    have := (s.getReg r.hi).isLt
    have := (s.getReg r.lo).isLt
    unfold input words
    exact (Nat.mod_eq_of_lt (by omega)).symm
  obtain ⟨steps, pc, out, mem, regs⟩ :=
    r.last.run code.sub fit hz hx (hn.trans (Nat.mod_eq_of_lt small).symm)
  refine ⟨branch.trans steps, ?_, out, mem, regs⟩
  rw [pc]
  change s.pc + 4 + 16 = _
  rw [BitVec.add_assoc]
  rfl

/-- Any quotient correction leaving the other registers intact suffices.
The two output words represent the entire remainder, without truncation. -/
theorem reduce (hl : l < 4) (x : BitVec 144) (ready : r.Ready l x t)
    (hq : (s.getReg r.q).toNat = x.toNat / newNX l)
    (keep : ∀ i, i ≠ r.q → s.getReg i = t.getReg i)
    (code : r.ReduceCode im s) :
    let u := r.finish s
    Steps im s (r.cost s) (r.cost s) u ∧ u.pc = s.pc + 20 ∧
    r.output u = divide l x ∧ r.input u = x.toNat % newNX l ∧
    (∀ p, u.getMem p = s.getMem p) ∧
    ∀ i, i ≠ r.lo → i ≠ r.hi → i ≠ r.tmp → u.getReg i = s.getReg i := by
  have nd := r.free
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨_, lq, _⟩, ⟨hq', _⟩, ⟨qn, qm, qa, _, qt, _⟩, _⟩ := nd
  obtain ⟨hn, _, _, size, _⟩ := widths l hl
  have md := Nat.mod_lt x.toNat hn
  have n : r.modulus s = newNX l := by
    rw [modulus, keep _ (Ne.symm qm), keep _ (Ne.symm qn)]
    exact ready.n
  have z : r.input s =
      (if s.getReg r.a = s.getReg r.q then 0 else newNX l) + x.toNat % newNX l := by
    have e := ready.z
    rw [ready.q] at e
    rw [input, keep _ hq', keep _ lq, keep _ (Ne.symm qa), ready.saved, ready.q]
    simp only [← BitVec.toNat_inj, hq]
    exact e.trans (residual hl x).2.2
  obtain ⟨steps, pc, out, mem, regs⟩ :=
    r.reduceSteps code _ _ (size.trans (by decide)) (by omega) n z
  refine ⟨steps, pc, ?_, out, mem, regs⟩
  obtain ⟨quot, rem⟩ := divide_eq hl x
  apply Prod.ext <;> apply BitVec.toNat_inj.mp
  · rw [output, Prod.fst, regs _ (Ne.symm lq) (Ne.symm hq') qt, hq, quot]
  · rw [output, Prod.snd, BitVec.toNat_ofNat, out, Nat.mod_eq_of_lt (by omega), rem]

#print axioms reduce
end Alias29.U2752.DrawResidual.Registers
