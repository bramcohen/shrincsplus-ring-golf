import SignNarrow2752
import SignLogImage2752

/-! Narrow row execution on the failure-log image. Adapted from
SignNarrow2752. See docs/reduction/SignLogBootSeed2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.BootNarrow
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


theorem run (pc : s.pc = 0x1114) :
    ∃ t, Steps image s 3589 3589 t ∧ t.pc = 0x1154 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a : Word, a.toNat < 160256 ∨ 163440 ≤ a.toNat → t.getMem a = s.getMem a := by
  have partialRun (n : ℕ) (bound : n ≤ 398) :
      ∃ t, Steps image s (7+9*n) (7+9*n) t ∧ Cursor t n ∧ t.getReg .x2 = s.getReg .x2 ∧
        ∀ a : Word, a.toNat < 160256 ∨ 163440 ≤ a.toNat → t.getMem a = s.getMem a := by
    induction n with
    | zero =>
      obtain ⟨u,run,c,regs,mem⟩ := setup_run pc
      exact ⟨u,run,c,regs _ (by decide),fun a _ => mem a⟩
    | succ n ih =>
      obtain ⟨u,run,c,x2,mem⟩ := ih (by omega)
      obtain ⟨v,more,d,regs,_,_,out⟩ := body_run c bound
      refine ⟨v,(run.trans more).of_eq (by omega) (by omega),d,
        (regs .x2 (by decide)).trans x2,?_⟩
      intro a ha
      have ne : a ≠ addr 160256 n := by
        intro eq
        rw [eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      rw [out, if_neg ne, mem a ha]
  obtain ⟨t,steps,c,x2,keep⟩ := partialRun 398 le_rfl
  exact ⟨t,steps,c.pc,x2,keep⟩

end Alias29.U2752.SignerLog.Scan.BootNarrow
