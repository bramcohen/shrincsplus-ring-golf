import PairSelectorHalfData

/-! §3.4. A reference loop for a 19-word absorbing round that subtracts
two from x16. The caller initializes x8 to the row base and x16 to
x8 + 2 * remaining. The first test is BEQ, later tests are BNE. Both
cost one cycle and select the same LHU or exit. x9 is free. -/

namespace Alias29.U2752.PairSelector.Half
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (layer)
set_option autoImplicit false

/-- BEQ x16,x8,+88, LHU x10,-2(x16), body, BNE x16,x8,-80. -/
def code (body : List (BitVec 32)) : List (BitVec 32) :=
  0x04880c63 :: 0xffe85503 :: (body ++ [0xfa8818e3])

/-- Use the address of the LHU as the origin for the back edge. -/
structure Layout (im : Image) (pc : Word) (body : List (BitVec 32)) : Prop where
  first : CodeAt im (pc - 4#64) [0x04880c63]
  pick : CodeAt im pc [0xffe85503]
  core : CodeAt im (pc + 4#64) body
  back : CodeAt im (pc + 80#64) [0xfa8818e3]

def AtGate (s : MachineState) (pc : Word) : Prop := s.pc = pc - 4#64 ∨ s.pc = pc + 80#64

structure Setup (s : MachineState) (base : Nat) (l : Fin 4) (i : Fin 9) : Prop where
  cursor : s.getReg .x8 = rowAddress base l i
  table : Present s base

structure Chosen (s t : MachineState) (pc : Word) (p : Nat) : Prop where
  next : t.pc = pc + 4#64
  source : t.getReg .x10 = BitVec.ofNat 64 (0x3600 + 72*p + 8)
  regs : RegsPreserved [.x10] s t
  mem : ∀ a, t.getMem a = s.getMem a

variable {im : Image} {pc entryPC : Word} {body : List (BitVec 32)} {s u v : MachineState}
  {base n p : Nat} {l : Fin 4} {i : Fin 9}

theorem layoutAt (hc : CodeAt im entryPC (code body)) (len : body.length = 19) :
    Layout im (entryPC + 4#64) body := by
  have size : (code body).length = 22 := by simp [code, len]
  have front := CodeAt.sub hc 0 1 (by omega)
  have load := CodeAt.sub hc 1 1 (by omega)
  have mid := CodeAt.sub hc 2 19 (by omega)
  have last := CodeAt.sub hc 21 1 (by omega)
  rw [Nat.mul_zero, BitVec.add_zero] at front
  change CodeAt im (entryPC + 8#64) ((body ++ [0xfa8818e3]).take 19) at mid
  change CodeAt im (entryPC + 84#64) (((body ++ [0xfa8818e3]).drop 19).take 1) at last
  rw [← len, List.take_left] at mid
  rw [← len, List.drop_left] at last
  exact ⟨by rw [BitVec.add_sub_cancel]; exact front, load,
    by rw [BitVec.add_assoc]; exact mid, by rw [BitVec.add_assoc]; exact last⟩

private theorem branch (h : Layout im pc body) (gate : AtGate s pc) :
    Steps im s 1 1 (s.setPC (if s.getReg .x16 = s.getReg .x8 then pc + 84#64 else pc)) := by
  rcases gate with hp | hp
  · have op : fetch im s = some (.base (.BEQ .x16 .x8 88#13)) := CodeAt.fetch h.first s hp
    refine Steps.step op ?_ (Steps.refl _)
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp, if_true, beq_iff_eq]
    split
    · rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    · exact congrArg (fun q => some (s.setPC q)) (BitVec.sub_add_cancel pc 4#64)
  · have op : fetch im s = some (.base (.BNE .x16 .x8 8112#13)) := CodeAt.fetch h.back s hp
    refine Steps.step op ?_ (Steps.refl _)
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp, if_true, bne_iff_ne,
      ne_eq, BitVec.add_assoc, show 80#64 + signExtend13 8112#13 = 0#64 by decide, BitVec.add_zero]
    by_cases eq : s.getReg .x16 = s.getReg .x8
    · rw [if_pos eq, if_neg (not_not.mpr eq)]
      rfl
    · rw [if_neg eq, if_pos eq]

/-- For an empty digit or an exhausted row, skip the load and the entire
round. No table or template access is required on this path. -/
theorem exit (h : Layout im pc body) (gate : AtGate s pc)
    (cnt : s.getReg .x16 = s.getReg .x8) :
    Steps im s 1 1 (s.setPC (pc + 84#64)) := by
  simpa only [if_pos cnt] using branch h gate

/-- The cursor points just past the desired halfword. -/
theorem dispatch (h : Layout im pc body) (hp : s.pc = pc)
    (setup : Setup s base l i) (cnt : s.getReg .x16 = s.getReg .x8 + BitVec.ofNat 64 (2*(n+1)))
    (ok : n < (layer l.val).width - 1) :
    ∃ u, Steps im s 1 1 u ∧ Chosen s u pc ((layer l.val).schedule i n) ∧
      CodeAt im u.pc body := by
  have op : fetch im s = some (.base (.LHU .x10 .x16 4094#12)) := CodeAt.fetch h.pick s hp
  have addr : s.getReg .x16 + signExtend12 4094#12 =
      rowAddress base l i + BitVec.ofNat 64 (2*n) := by
    rw [cnt, setup.cursor, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_assoc, show 2#64 + signExtend12 4094#12 = 0#64 by decide, BitVec.add_zero]
  obtain ⟨valid, value⟩ := setup.table.address l i ok
  let ptr := BitVec.ofNat 64 (0x3600 + 72 * (layer l.val).schedule i n + 8)
  let u := (s.setReg .x10 ptr).setPC (pc + 4#64)
  refine ⟨u, Steps.step op ?_ (Steps.refl _), ⟨rfl, rfl, ?_, fun a => rfl⟩, h.core⟩
  · simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp, addr, valid, value,
      if_true]
    rfl
  · intro r hr
    have diff : Reg.x10 ≠ r := by simpa only [List.mem_singleton, ne_eq, eq_comm] using hr
    simp only [u, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ diff]

/-- Either branch and the LHU cost two ordinary cycles together. -/
theorem enter (h : Layout im pc body) (gate : AtGate s pc)
    (setup : Setup s base l i) (cnt : s.getReg .x16 = s.getReg .x8 + BitVec.ofNat 64 (2*(n+1)))
    (ok : n < (layer l.val).width - 1) :
    ∃ u, Steps im s 2 2 u ∧ Chosen s u pc ((layer l.val).schedule i n) ∧
      CodeAt im u.pc body := by
  have nonzero : s.getReg .x16 ≠ s.getReg .x8 := by
    have bound := (lookup l i n ok).1
    intro eq
    have zero := BitVec.add_right_eq_self.mp (cnt.symm.trans eq)
    have bad := congrArg BitVec.toNat zero
    rw [bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_zero] at bad
    omega
  have test := branch h gate
  rw [if_neg nonzero] at test
  have ready : Setup (s.setPC pc) base l i :=
    ⟨setup.cursor, setup.table.keep (fun _ _ _ _ => rfl)⟩
  obtain ⟨u, step, out, core⟩ := dispatch h rfl ready cnt ok
  exact ⟨u, test.trans step, ⟨out.next, out.source, out.regs, out.mem⟩, core⟩

theorem Chosen.again (out : Chosen s u pc p) (setup : Setup s base l i)
    (next : v.pc = u.pc + 76#64) (cursor : v.getReg .x8 = u.getReg .x8)
    (same : ∀ a : Word, 0x38d0 ≤ a.toNat → base < a.toNat + 8 → a.toNat < base + 1160 →
      v.getMem a = u.getMem a) :
    AtGate v pc ∧ Setup v base l i := by
  refine ⟨Or.inr ?_, ?_, ?_⟩
  · rw [next, out.next, BitVec.add_assoc]
    rfl
  · rw [cursor, out.regs _ (by decide), setup.cursor]
  · exact setup.table.keep fun a ha hb hc => (same a ha hb hc).trans (out.mem a)

#print axioms layoutAt
#print axioms exit
#print axioms dispatch
#print axioms enter
#print axioms Chosen.again
end Alias29.U2752.PairSelector.Half
