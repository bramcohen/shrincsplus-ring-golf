import VerifierCombineCode

/-! The common six-instruction tail writes a 32-byte record, then
moves to the next descriptor and output slot. -/

namespace Alias29.U2752.Verifier.Combine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

structure Space (p : Word) : Prop where
  aligned : p.toNat % 8 = 0
  fits : p.toNat + 32 ≤ MEMORY_BYTES

private theorem Space.valid {p : Word} (h : Space p) (off : Word)
    (hi : off.toNat ≤ 24) (al : off.toNat % 8 = 0) : accessValid (p + off) 8 = true := by
  obtain ⟨align, room⟩ := h
  unfold MEMORY_BYTES at room
  simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : p.toNat + off.toNat < 2^64)]
  constructor <;> omega

def cost (n : Nat) := beforeStores n + 6

theorem cost_eq (n : Nat) : cost n = if n = 0 then 12 else if n = 62 then 16 else 17 := by
  unfold cost beforeStores
  split_ifs <;> rfl

def record (t : MachineState) (p : Word) :=
  limbs (t.getMem p) (t.getMem (p+8)) (t.getMem (p+16))

structure Done (s t : MachineState) : Prop where
  pc : t.pc = s.pc + 112
  descriptor : t.getReg .x12 = s.getReg .x12 + 32
  output : t.getReg .x13 = s.getReg .x13 + 32
  result : record t (s.getReg .x13) = field s
  modulus : t.getMem (s.getReg .x13 + 24) = s.getReg .x22
  regs : RegsPreserved ([.x12,.x13] ++ scratch) s t
  frame : ∀ p : Word, p.toNat < (s.getReg .x13).toNat ∨ (s.getReg .x13).toNat + 32 ≤ p.toNat →
    t.getMem p = s.getMem p

variable {im : Image} {s t u : MachineState}

theorem Done.words (d : Done s t) :
    let p := s.getReg .x13
    (t.getMem p).toNat = field s % 2^64 ∧
    (t.getMem (p+8)).toNat = field s / 2^64 % 2^64 ∧
    (t.getMem (p+16)).toNat = field s / 2^128 :=
  readback d.result

private theorem inside (u : MachineState) (pc off : Word) :
    (stores.res.st.toState u pc).getMem (u.getReg .x13 + off) =
      if off = 24 then u.getReg .x22 else if off = 16 then u.getReg .x25
      else if off = 8 then u.getReg .x24 else if off = 0 then u.getReg .x23
      else u.getMem (u.getReg .x13 + off) := by
  simp only [SymState.toState_getMem, stores.res, memEval, Addr.eval, E.eval, BitVec.add_right_inj]
  rfl

private theorem outside (h : Space (u.getReg .x13)) (pc p : Word)
    (hp : p.toNat < (u.getReg .x13).toNat ∨ (u.getReg .x13).toNat + 32 ≤ p.toNat) :
    (stores.res.st.toState u pc).getMem p = u.getMem p := by
  have bound := h.fits
  unfold MEMORY_BYTES at bound
  have ne (off : Word) (ho : off.toNat < 32) : p ≠ u.getReg .x13 + off := by
    intro eq
    rw [eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at hp
    omega
  change (if p = u.getReg .x13 + 24 then u.getReg .x22
    else if p = u.getReg .x13 + 16 then u.getReg .x25
    else if p = u.getReg .x13 + 8 then u.getReg .x24
    else if p = u.getReg .x13 + 0 then u.getReg .x23 else u.getMem p) = _
  rw [if_neg (ne 24 (by decide)), if_neg (ne 16 (by decide)), if_neg (ne 8 (by decide)),
    if_neg (ne 0 (by decide))]

/-- The actual combine instructions up to, and excluding, the loop's
back edge. Neither the high digit nor the two loaded words need bounds. -/
theorem run (hc : CodeAt im s.pc combine) (hw : Width (width s)) (out : Space (s.getReg .x13)) :
    ∃ t, Steps im s (cost (width s)) (cost (width s)) t ∧ Done s t := by
  obtain ⟨u, first, a⟩ := prepare hc hw
  have ptr := a.regs .x13 (by decide)
  have space : Space (u.getReg .x13) := ptr.symm ▸ out
  have ok : stores.res.obligs u := by
    simp only [Result.obligs, stores.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals exact space.valid _ (by decide) (by decide)
  have tail := symRun_reloc stores rfl (CodeAt.sub hc 22 6 (by decide)) u a.pc ok
  refine ⟨_, first.trans tail, bv_reloc_off _ _ 4120 _ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (· + 32) (a.regs .x12 (by decide))
  · exact congrArg (· + 32) ptr
  · rw [record, ← ptr, ← a.result]
    have w (pc : Word) : (stores.res.st.toState u pc).getMem (u.getReg .x13) = u.getReg .x23 := by
      have z := inside u pc 0#64
      rw [BitVec.add_zero] at z
      exact z
    rw [w, inside, inside]
    rfl
  · rw [← ptr, inside]
    exact a.regs .x22 (by decide)
  · have last (pc : Word) : RegsPreserved [.x12,.x13] u (stores.res.st.toState u pc) :=
      SymState.regsPreserved rfl _ _
    exact a.regs.trans (last _) (fun _ h => List.mem_append_right _ h)
      (fun _ h => List.mem_append_left _ h)
  · intro p hp
    rw [← ptr] at hp
    rw [outside space _ _ hp, MachineState.getMem, a.mem]
    rfl

end Alias29.U2752.Verifier.Combine
