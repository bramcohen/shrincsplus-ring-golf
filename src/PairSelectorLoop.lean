import PairSelectorSteps

/-! §3.4. Put the four-word selector before a 19-word round, then
BNE x16,x0,-92. Enter at the branch for both empty and live digits.
The round must decrement x16, preserve x8, x9 and the table words,
and fall through to this branch. -/

namespace Alias29.U2752.PairSelector
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (layer)
set_option autoImplicit false

def gate : List (BitVec 32) := [0xfa0812e3]
def code (body : List (BitVec 32)) := choose ++ body ++ gate

structure Layout (im : Image) (pc : Word) (body : List (BitVec 32)) : Prop where
  pick : CodeAt im pc choose
  core : CodeAt im (pc + 16#64) body
  test : CodeAt im (pc + 92#64) gate

variable {im : Image} {pc : Word} {body : List (BitVec 32)} {s u v : MachineState}
  {base n p : Nat} {l : Fin 4} {i : Fin 9}

theorem layout (hc : CodeAt im pc (code body)) (len : body.length = 19) :
    Layout im pc body := by
  have size : (code body).length = 24 := by simp [code, choose, gate, len]
  have first := CodeAt.sub hc 0 4 (by omega)
  have mid := CodeAt.sub hc 4 19 (by omega)
  have last := CodeAt.sub hc 23 1 (by omega)
  rw [Nat.mul_zero, BitVec.add_zero] at first
  have c : code body = choose ++ (body ++ gate) := List.append_assoc _ _ _
  rw [c] at first mid last
  change CodeAt im (pc + 16#64) ((body ++ gate).take 19) at mid
  change CodeAt im (pc + 92#64) (((body ++ gate).drop 19).take 1) at last
  rw [← len, List.take_left] at mid
  rw [← len, List.drop_left] at last
  exact ⟨first, mid, last⟩

private theorem branch (h : Layout im pc body) (atGate : s.pc = pc + 92#64)
    (cnt : s.getReg .x16 = BitVec.ofNat 64 n) (small : n < 2^64) :
    Steps im s 1 1 (s.setPC (if n = 0 then pc + 96#64 else pc)) := by
  have op : fetch im s = some (.base (.BNE .x16 .x0 8100#13)) :=
    CodeAt.fetch h.test s atGate
  have flag : s.getReg .x16 = s.getReg .x0 ↔ n = 0 := by
    rw [cnt]
    change BitVec.ofNat 64 n = 0#64 ↔ _
    constructor
    · intro e
      have v := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt small] at v
      exact v
    · rintro rfl
      rfl
  have step : ordinaryStep s (.base (.BNE .x16 .x0 8100#13)) =
      some (s.setPC (if n = 0 then pc + 96#64 else pc)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, atGate, if_true]
    simp only [bne_iff_ne, ne_eq, flag]
    by_cases hn : n = 0
    · rw [if_pos hn, if_neg (not_not.mpr hn), BitVec.add_assoc]
      rfl
    · rw [if_neg hn, if_pos hn, BitVec.add_assoc,
        show 92#64 + signExtend13 8100#13 = 0#64 by decide, BitVec.add_zero]
  exact Steps.step op step (Steps.refl _)

/-- Zero remaining calls, including a digit of length zero. No control
row, valid pair or memory read is needed. -/
theorem exit (h : Layout im pc body) (atGate : s.pc = pc + 92#64)
    (cnt : s.getReg .x16 = 0#64) : Steps im s 1 1 (s.setPC (pc + 96#64)) :=
  branch (n:=0) h atGate cnt (by decide)

/-- Back edge and dispatch up to the first instruction of the round. -/
theorem enter (h : Layout im pc body) (atGate : s.pc = pc + 92#64)
    (setup : Setup s base l i) (cnt : s.getReg .x16 = BitVec.ofNat 64 (n+1))
    (ok : n < (layer l.val).width - 1) :
    ∃ u, Steps im s 5 5 u ∧ Chosen s u pc ((layer l.val).schedule i n) ∧
      CodeAt im u.pc body := by
  have width : ∀ k : Fin 4, (layer k.val).width ≤ 54 := by decide +kernel
  have back : Steps im s 1 1 (s.setPC pc) :=
    branch h atGate cnt (by have := width l; omega)
  have ready : Setup (s.setPC pc) base l i :=
    ⟨setup.cursor, setup.anchor, ⟨setup.table.above, setup.table.fits, setup.table.byte⟩⟩
  obtain ⟨steps, out⟩ := dispatch h.pick rfl ready cnt ok
  exact ⟨_, back.trans steps, ⟨out.next, out.source, out.regs, out.mem⟩, out.next.symm ▸ h.core⟩

/-- The selector can be used again after the round. Only the two
registers and the high memory words overlapping the table matter. -/
theorem Chosen.again (out : Chosen s u pc p) (setup : Setup s base l i)
    (next : v.pc = u.pc + 76#64) (cursor : v.getReg .x8 = u.getReg .x8)
    (anchor : v.getReg .x9 = u.getReg .x9)
    (same : ∀ a : Word, 0x38d0 ≤ a.toNat → base < a.toNat + 8 → a.toNat < base + 580 →
      v.getMem a = u.getMem a) :
    v.pc = pc + 92#64 ∧ Setup v base l i := by
  refine ⟨by rw [next, out.next, BitVec.add_assoc]; rfl, ?_, ?_, ?_⟩
  · rw [cursor, out.regs _ (by decide), setup.cursor]
  · rw [anchor, out.regs _ (by decide), setup.anchor]
  · exact setup.table.keep fun a ha hb hc => (same a ha hb hc).trans (out.mem a)

#print axioms layout
#print axioms exit
#print axioms enter
#print axioms Chosen.again
end Alias29.U2752.PairSelector
