import SignNarrow2752
import SignLogImage2752

/-! See docs/reduction/SignLogCapNarrow2752.md. -/
namespace Alias29.U2752.LogCap.NarrowRun
open SignerLog (image)
open Alias29.U2752.Signer.Narrow (addr difference clobbered setup body)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Dp
set_option autoImplicit false
set_option maxRecDepth 5000

private def setupCode : List (BitVec 32) :=
  [0x000261b7, 0x20018193, 0x00024237, 0x0b020213, 0x000272b7, 0x20028293, 0x18e00313]

private def bodyCode : List (BitVec 32) :=
  [0x0001b383, 0x00023403, 0x408383b3, 0x0072b023, 0x00818193, 0x00820213,
   0x00828293, 0xfff30313, 0xfe0310e3]

private theorem setup_at : CodeAt image 4372 setupCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem body_at : CodeAt image 4400 bodyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private structure Cursor (t : MachineState) (n : Nat) : Prop where
  pc : t.pc = if n < 398 then 4400 else 4436
  left : t.getReg .x3 = addr 156160 n
  right : t.getReg .x4 = addr 147632 n
  dst : t.getReg .x5 = addr 160256 n
  remaining : t.getReg .x6 = BitVec.ofNat 64 (398 - n)

variable {s t : MachineState} {n : Nat}

private theorem setup_run (pc : s.pc = 4372) :
    ∃ t, Steps image s 7 7 t ∧ Cursor t 0 ∧ RegsPreserved clobbered s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_sound setup setup_at s pc trivial, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem addr_next (b i : Nat) : addr b i + 8#64 = addr b (i+1) := by
  unfold addr
  rw [Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add (x := b + 8 * i)]

private theorem body_run (c : Cursor s n) (hn : n < 398) :
    ∃ t, Steps image s 9 9 t ∧ Cursor t (n+1) ∧ RegsPreserved clobbered s t ∧
      t.getReg .x7 = difference s n ∧ t.getReg .x8 = s.getMem (addr 147632 n) ∧
      ∀ a, t.getMem a = if a = addr 160256 n then difference s n else s.getMem a := by
  have ok : body.res.obligs s := by
    simp only [Result.obligs, body.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, c.left, c.right, c.dst, addr]
    exact ⟨valid8 (by omega) (by unfold MEMORY_BYTES; omega),
      valid8 (by omega) (by unfold MEMORY_BYTES; omega),
      valid8 (by omega) (by unfold MEMORY_BYTES; omega)⟩
  have sub : s.getReg .x6 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (398 - (n+1)) := by
    rw [c.remaining, show 398 - n = 398 - (n+1) + 1 by omega]
    exact bv_add_neg_one (by omega)
  have branch : (s.getReg .x6 + 0xffffffffffffffff#64 != 0#64) = true ↔ n+1 < 398 := by
    rw [sub, bne_iff_ne, Ne, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega)]
    simp only [BitVec.toNat_zero]
    omega
  refine ⟨_, symRun_sound body body_at s (c.pc.trans (if_pos hn)) ok, ⟨?_, ?_, ?_, ?_, sub⟩,
    SymState.regsPreserved rfl s _, ?_, ?_, fun a => ?_⟩
  · simp only [Result.toState_pc, body.res, E.eval, CmpOp.eval, BinOp.eval, branch]
    rfl
  · change s.getReg .x3 + 8#64 = _
    rw [c.left, addr_next]
  · change s.getReg .x4 + 8#64 = _
    rw [c.right, addr_next]
  · change s.getReg .x5 + 8#64 = _
    rw [c.dst, addr_next]
  · change s.getMem (s.getReg .x3) - s.getMem (s.getReg .x4) = _
    rw [c.left, c.right]; rfl
  · exact congrArg s.getMem c.right
  · simp only [Result.toState_getMem, body.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, c.left, c.right, c.dst, difference]


private structure Partial (s t : MachineState) (n : Nat) : Prop where
  cursor : Cursor t n
  regs : RegsPreserved clobbered s t
  last : ∀ i, n = i + 1 →
    t.getReg .x7 = difference s i ∧ t.getReg .x8 = s.getMem (addr 147632 i)
  row : ∀ i < n, t.getMem (addr 160256 i) = difference s i
  other : ∀ a, (∀ i < n, a ≠ addr 160256 i) → t.getMem a = s.getMem a

private theorem partial_run (pc : s.pc = 4372) (hn : n ≤ 398) :
    ∃ t, Steps image s (7 + 9*n) (7 + 9*n) t ∧ Partial s t n := by
  induction n with
  | zero =>
    obtain ⟨t, steps, c, regs, mem⟩ := setup_run pc
    exact ⟨t, steps, c, regs, fun _ h => by omega, fun _ h => by omega, fun a _ => mem a⟩
  | succ n ih =>
    obtain ⟨u, steps, part⟩ := ih (by omega)
    obtain ⟨t, more, c, regs, r7, r8, changeMem⟩ := body_run part.cursor hn
    have left : u.getMem (addr 156160 n) = s.getMem (addr 156160 n) :=
      part.other _ fun _ hi => ofNat_ne (by omega) (by omega) (by omega)
    have right : u.getMem (addr 147632 n) = s.getMem (addr 147632 n) :=
      part.other _ fun _ hi => ofNat_ne (by omega) (by omega) (by omega)
    have d : difference u n = difference s n := by rw [difference, left, right]; rfl
    refine ⟨t, (steps.trans more).of_eq (by omega) (by omega), c,
      part.regs.trans regs (fun _ h => h) (fun _ h => h), ?_, ?_, ?_⟩
    · intro i hi
      obtain rfl := Nat.succ.inj hi
      exact ⟨r7.trans d, r8.trans right⟩
    · intro i hi
      rw [changeMem, d]
      by_cases eq : i = n
      · subst i; rw [if_pos rfl]
      · have ne : addr 160256 i ≠ addr 160256 n := ofNat_ne (by omega) (by omega) (by omega)
        rw [if_neg ne, part.row i (by omega)]
    · intro a outside
      rw [changeMem, if_neg (outside n (by omega))]
      exact part.other _ fun i hi => outside i (by omega)

theorem run (pc : s.pc = 4372) : ∃ t, Steps image s 3589 3589 t ∧ Signer.Narrow.Done s t := by
  obtain ⟨t, steps, h⟩ := partial_run pc (n := 398) le_rfl
  obtain ⟨x7, x8⟩ := h.last 397 rfl
  exact ⟨t, steps, h.cursor.pc, h.regs, h.cursor.left, h.cursor.right, h.cursor.dst,
    h.cursor.remaining, x7, x8, h.row, h.other⟩

#print axioms run
end Alias29.U2752.LogCap.NarrowRun
