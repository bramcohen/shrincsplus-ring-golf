import VerifierSiblingCode
import VerifierSiblingFields

/-! Relocatable path-record loads, both multiply-add routes and the
branch on the high eight bits of the split route's reconstructed body. -/
namespace Alias29.U2752.Verifier.Sibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Last (wide expand_eq)
open Wire (pathMod)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def scratch : List Reg := [.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x24]

structure Frame (s t : MachineState) : Prop where
  next : t.getReg .x24 = s.getReg .x24 + 32
  regs : RegsPreserved scratch s t
  mem : ∀ p, t.getMem p = s.getMem p

def value (s : MachineState) := wide (s.getReg .x6) (s.getReg .x7)

structure Done (s t : MachineState) (m q : ℕ) : Prop extends Frame s t where
  pc : t.pc = s.pc + 228
  result : value t = recover m q (current s)

structure Checked (s t : MachineState) (m q : ℕ) : Prop extends Frame s t where
  pc : t.pc = s.pc + if body m q (current s) < 2^120 then 184 else 172
  result : value t = body m q (current s)
  digit : (t.getReg .x10).toNat = q % 131

variable {im : Image} {s t : MachineState} {k : Fin 4} {i : Fin 36} {q : ℕ}

private def modulusWord (s : MachineState) := s.getMem (s.getReg .x24 + 24)

private theorem Entry.mask_word (e : Entry s k i q) :
    (modulusWord s + 0xffffffffffffffff#64).toNat = pathMod k i - 1 := by
  obtain ⟨pos,small⟩ := sizes k i
  rw [modulusWord, BitVec.toNat_add, e.modulus,
    show (0xffffffffffffffff#64).toNat = 2^64 - 1 by rfl]
  omega

private theorem Entry.read (e : Entry s k i q) (code : CodeAt im s.pc sibling) :
    Steps im s 7 7 (dispatch.res.st.toState s
      (s.pc + if pathMod k i &&& (pathMod k i - 1) = 0 then 196 else 28)) := by
  have valid : dispatch.res.obligs s := by
    simp only [Result.obligs, dispatch.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_, ?_, ?_⟩
    all_goals exact e.valid _ (by decide) (by decide)
  have atStart : CodeAt im s.pc (part 0 7) := by
    have h := CodeAt.sub code 0 7 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at h
    exact h
  have run := symRun_reloc dispatch rfl atStart s rfl valid
  have pc : dispatch.res.pc.eval s =
      if pathMod k i &&& (pathMod k i - 1) = 0 then 4292 else 4124 := by
    change (if ((modulusWord s + 0xffffffffffffffff#64) &&& modulusWord s) == 0#64
      then (4292 : Word) else 4124) = _
    have eq : (modulusWord s).toNat = pathMod k i := e.modulus
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, e.mask_word, eq,
      show (0#64).toNat = 0 by rfl, Nat.and_comm (pathMod k i - 1)]
  rw [pc] at run
  split <;> rename_i h
  · rw [if_pos h, bv_reloc_eq _ 4292 196 rfl] at run
    exact run
  · rw [if_neg h, bv_reloc_eq _ 4124 28 rfl] at run
    exact run

/-- A masked sibling needs only one AND and one multiply-add after
the dispatch branch. -/
theorem Entry.masked_run (e : Entry s k i q) (code : CodeAt im s.pc sibling)
    (mask : pathMod k i &&& (pathMod k i - 1) = 0) :
    ∃ t, Steps im s 15 24 t ∧ Done s t (pathMod k i) q := by
  have first := e.read code
  rw [if_pos mask] at first
  let u := dispatch.res.st.toState s (s.pc + 196)
  have tail := symRun_reloc masked rfl (CodeAt.sub code 49 8 (by decide)) u rfl trivial
  have low : (u.getReg .x20 &&& u.getReg .x5).toNat = current s % pathMod k i := by
    change (s.getReg .x20 &&& (modulusWord s + 0xffffffffffffffff#64)).toNat = _
    rw [BitVec.toNat_and, e.mask_word]
    exact mask_eq k i _ _ mask
  have fields : wide (u.getReg .x7) (u.getReg .x8) = q := e.loaded
  have m : (u.getReg .x9).toNat = pathMod k i := e.modulus
  have eq : wide (u.getReg .x7) (u.getReg .x8) * (u.getReg .x9).toNat +
      (u.getReg .x20 &&& u.getReg .x5).toNat = recover (pathMod k i) q (current s) := by
    rw [fields, low, m, recover, if_pos mask, Nat.mul_comm]
  have fit : recover (pathMod k i) q (current s) < 2^128 := by
    rw [recover, if_pos mask]
    exact (e.short_fit mask).trans (by decide)
  refine ⟨_, first.trans tail, ⟨⟨rfl, ?_, fun _ => rfl⟩, bv_reloc_off _ _ 4128 _ rfl, ?_⟩⟩
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl
  · exact (expand_eq _ _ _ _ (eq.trans_lt fit)).trans eq

/-- The split route has exactly one data-dependent branch after the
loads. Leave the accepted and rejecting PCs explicit. -/
theorem Entry.checked (e : Entry s k i q) (code : CodeAt im s.pc sibling)
    (split : pathMod k i &&& (pathMod k i - 1) ≠ 0) :
    ∃ t, Steps im s 43 88 t ∧ Checked s t (pathMod k i) q := by
  have first := e.read code
  rw [if_neg split] at first
  let u := dispatch.res.st.toState s (s.pc + 28)
  let v := divide.res.st.toState u (s.pc + 92)
  let w := residue.res.st.toState v (s.pc + 136)
  let z := multiply.res.st.toState w (s.pc + 164)
  have uv : Steps im u 16 34 v := by
    have r := symRun_reloc divide rfl (CodeAt.sub code 7 16 (by decide)) u rfl trivial
    rw [show divide.res.pc.eval u = 4160 from rfl, bv_reloc_off _ _ 4160 92 rfl] at r
    exact r
  have vw : Steps im v 11 29 w := by
    have r := symRun_reloc residue rfl (CodeAt.sub code 23 11 (by decide)) v rfl trivial
    rw [show residue.res.pc.eval v = 4140 from rfl, bv_reloc_off _ _ 4140 136 rfl] at r
    exact r
  have wz : Steps im w 7 16 z := by
    have r := symRun_reloc multiply rfl (CodeAt.sub code 34 7 (by decide)) w rfl trivial
    rw [show multiply.res.pc.eval w = 4124 from rfl, bv_reloc_off _ _ 4124 164 rfl] at r
    exact r
  have d := split_eq (u.getReg .x7) (u.getReg .x8)
  have fields : wide (u.getReg .x7) (u.getReg .x8) = q := e.loaded
  rw [fields] at d
  have div : wide (w.getReg .x7) (w.getReg .x8) = q / 131 := d.1
  have m : (w.getReg .x9).toNat = pathMod k i := e.modulus
  have low : (w.getReg .x6).toNat = current s % 2^120 % pathMod k i := by
    obtain ⟨pos,small⟩ := sizes k i
    rw [← m] at pos small ⊢
    exact label_eq (s.getReg .x20) (s.getReg .x21) _ pos small
  have eq : wide (w.getReg .x7) (w.getReg .x8) * (w.getReg .x9).toNat +
      (w.getReg .x6).toNat = body (pathMod k i) q (current s) := by
    rw [div, low, m, body, Nat.mul_comm]
  have val : value z = body (pathMod k i) q (current s) :=
    (expand_eq _ _ _ _ (eq.trans_lt e.body_fit)).trans eq
  have r := symRun_reloc test rfl (CodeAt.sub code 41 2 (by decide)) z rfl trivial
  have pc : test.res.pc.eval z + (s.pc + 164 - 4096) =
      s.pc + if body (pathMod k i) q (current s) < 2^120 then 184 else 172 := by
    have ok : ((z.getReg .x7 >>> 56) == 0#64) = true ↔
        body (pathMod k i) q (current s) < 2^120 := by
      rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (0#64).toNat = 0 by rfl, ← val, value, wide]
      omega
    change (if (z.getReg .x7 >>> 56) == 0#64 then (4116 : Word) else 4104) + _ = _
    rw [if_congr ok rfl rfl]
    split
    · exact bv_reloc_off _ _ _ _ rfl
    · exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, (((first.trans uv).trans vw).trans wz).trans r,
    ⟨⟨rfl, ?_, fun _ => rfl⟩, pc, val, d.2⟩⟩
  intro reg hr
  cases reg <;> first | exact absurd hr (by decide) | rfl

end Alias29.U2752.Verifier.Sibling
