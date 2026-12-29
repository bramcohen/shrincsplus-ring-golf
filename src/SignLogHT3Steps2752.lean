import SignLogHT3Window2752
import IssuedPaths

/-! Simulate the unchanged leaf routine on the log signer. Start the installed
run with a zero return link, and replace that link throughout the execution.
This makes it impossible for the installed trace to include a caller instruction
after the return. The actual invocation can have any return address. -/

namespace Alias29.U2752.SignerLog.HT3Build
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

variable {s t u : MachineState} {p r : Word}

/-- Restore the caller's link in every state. Only the return changes the PC.
As in JALR, x1 retains its low bit while the destination clears it. -/
def relink (r : Word) (s : MachineState) : MachineState :=
  (s.setReg .x1 r).setPC (if s.pc = 0 then r &&& ~~~1#64 else s.pc)

theorem Inside.active (inside : Inside s) (r : Word) :
    relink r s = s.setReg .x1 r := by
  have start : 0 < (base).toNat := by decide
  have nz : s.pc ≠ 0 := by
    intro e
    simp only [Inside, e, body, helper, decide_eq_true_eq,
      show (0 : Word).toNat = 0 from rfl] at inside
    omega
  rw [relink, if_neg nz]
  rfl

private theorem Inside.called (inside : Inside s) (h : helper s.pc) :
    body (s.getReg .x31 &&& ~~~1#64) := by
  rcases inside with main | sub
  · simp only [body, helper, decide_eq_true_eq] at main h
    omega
  · exact sub.2

private theorem advance (inv : Invariant s) (here : Inside s) (r : Word)
    (go : follows s.pc p) (link : u.getReg .x1 = s.getReg .x1)
    (call : u.getReg .x31 = s.getReg .x31) :
    Invariant (u.setPC p) ∧ (u.setReg .x1 r).setPC p = relink r (u.setPC p) := by
  have dest : Inside (u.setPC p) := by
    rw [follows, Bool.or_eq_true, Bool.and_eq_true] at go
    rcases go with main | ⟨h, sub⟩
    · exact .inl main
    · exact .inr ⟨sub, by rw [MachineState.getReg_setPC, call]; exact here.called h⟩
  exact ⟨⟨by rw [MachineState.getReg_setPC, link, inv.1], .inr dest⟩, (dest.active r).symm⟩

private theorem write (inv : Invariant s) (here : Inside s) (r : Word)
    (go : follows s.pc p) {rd : Reg} (h1 : rd ≠ .x1) (h31 : rd ≠ .x31) (v : Word) :
    Invariant ((s.setReg rd v).setPC p) ∧
      ((s.setReg .x1 r).setReg rd v).setPC p = relink r ((s.setReg rd v).setPC p) := by
  have commute : (s.setReg .x1 r).setReg rd v = (s.setReg rd v).setReg .x1 r := by
    by_cases zero : rd = .x0
    · subst rd; rfl
    rw [setReg_of_ne _ _ zero, setReg_of_ne s _ zero]
    simp only [setReg_of_ne (r := .x1) _ _ (by decide)]
    apply MachineState.ext' <;> try rfl
    funext a
    by_cases e : a = rd
    · subst a; simp [h1]
    · simp [e]
  rw [commute]
  exact advance inv here r go (MachineState.getReg_setReg_ne s _ _ v h1)
    (MachineState.getReg_setReg_ne s _ _ v h31)

private theorem read_src (s : MachineState) (r : Word) {a : Src} (ha : source a) :
    a.eval (s.setReg .x1 r) = a.eval s := by
  cases a with
  | reg x =>
    simp only [source, decide_eq_true_eq] at ha
    exact MachineState.getReg_setReg_ne s _ _ r ha.symm
  | imm | pc => rfl

private theorem move (inv : Invariant s) (here : Inside s) (r : Word) {m : Micro}
    (ok : allowed s.pc m) (step : m.exec s = some t) :
    Invariant t ∧ m.exec (s.setReg .x1 r) = some (relink r t) := by
  cases m <;> simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok <;>
    simp only [Micro.exec, Option.some.injEq] at step ⊢
  case alu rd op a b =>
    obtain ⟨⟨⟨⟨h1,h31⟩,ha⟩,hb⟩,go⟩ := ok
    subst t
    rw [read_src s r ha, read_src s r hb]
    exact write inv here r go h1 h31 _
  case load k rd rs off =>
    obtain ⟨⟨h1,h31,hs⟩,go⟩ := ok
    rw [MachineState.getReg_setReg_ne s _ _ r hs.symm]
    split at step
    next valid =>
      rw [if_pos valid, Option.some.injEq]
      cases step
      have same (a : Word) : k.read (s.setReg .x1 r) a = k.read s a := by cases k <;> rfl
      rw [same]
      exact write inv here r go h1 h31 _
    next => cases step
  case store k a b off =>
    obtain ⟨⟨ha,hb⟩,go⟩ := ok
    rw [MachineState.getReg_setReg_ne s _ _ r ha.symm, MachineState.getReg_setReg_ne s _ _ r hb.symm]
    split at step
    next valid =>
      rw [if_pos valid, Option.some.injEq]
      cases step
      cases k <;> exact advance inv here r go rfl rfl
    next => cases step
  case branch op a b off =>
    obtain ⟨⟨⟨ha,hb⟩,yes⟩,no⟩ := ok
    subst t
    rw [MachineState.getReg_setReg_ne s _ _ r ha.symm, MachineState.getReg_setReg_ne s _ _ r hb.symm]
    split <;> first | exact advance inv here r yes rfl rfl | exact advance inv here r no rfl rfl
  case jal rd off =>
    subst t
    rcases ok with ⟨rfl,go⟩ | ⟨⟨rfl,ret⟩,sub⟩
    · exact advance inv here r go rfl rfl
    · have dest : Inside ((s.setReg .x31 (s.pc+4)).setPC (s.pc+off)) := .inr ⟨sub,ret⟩
      refine ⟨⟨inv.1, .inr dest⟩, ?_⟩
      rw [dest.active]
      apply MachineState.ext' <;> try rfl
      funext a; cases a <;> rfl
  case jalr rd rs off =>
    subst t
    obtain ⟨⟨rfl,rfl⟩,ret⟩ := ok
    rcases ret with rfl | ⟨rfl,sub⟩
    · rw [inv.1]
      exact ⟨⟨inv.1, .inl rfl⟩, by simp only [BitVec.add_zero]; rfl⟩
    · simp only [BitVec.add_zero]
      exact advance inv here r (by rw [follows, here.called sub]; rfl) rfl rfl

theorem Invariant.steps {k c : ℕ} (inv : Invariant s) (r : Word)
    (run : Steps Signer.image s k c t) :
    Invariant t ∧ Steps image (relink r s) k c (relink r t) := by
  induction run with
  | refl => exact ⟨inv, .refl _⟩
  | @step s u t i k c op step _ ih =>
    obtain ⟨_,here,same,ok⟩ := inv.fetched op
    unfold checked at ok
    split at ok
    next h => exact absurd (isEcall_eq h) (ordinaryStep_ne_ecall step)
    next =>
      cases typ : classify i with
      | none => simp [typ] at ok
      | some m =>
        rw [typ] at ok
        rw [classify_sound typ] at step
        obtain ⟨next,first⟩ := move inv here r (m := m) ok step
        obtain ⟨last,rest⟩ := ih next
        rw [here.active]
        exact ⟨last, .step (i := i) same ((classify_sound typ _).trans first) rest⟩

theorem Invariant.hash (inv : Invariant s) (r : Word) (a : BitVec 256)
    (op : fetch Signer.image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s) :
    Invariant (writeHash s a) ∧ Issued.QueryAt image (hashInput s) (relink r s) ∧
      writeHash (relink r s) a = relink r (writeHash s a) := by
  obtain ⟨_,here,same,ok⟩ := inv.fetched op
  have go : follows s.pc (s.pc+4) := ok
  have dest := advance (u := writeHash s a) inv here r go rfl rfl
  rw [here.active]
  exact ⟨dest.1, ⟨same,mode,valid,rfl⟩, dest.2⟩

/-- One ordinary step of the installed builder, relinked onto the log image. -/
theorem Invariant.step1 {i : Instruction} (inv : Invariant s) (r : Word)
    (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    Invariant t ∧ fetch image (relink r s) = some i ∧
      ordinaryStep (relink r s) i = some (relink r t) := by
  obtain ⟨_,here,same,ok⟩ := inv.fetched op
  unfold checked at ok
  split at ok
  next h => exact absurd (isEcall_eq h) (ordinaryStep_ne_ecall step)
  next =>
    cases typ : classify i with
    | none => simp [typ] at ok
    | some m =>
      rw [typ] at ok
      rw [classify_sound typ] at step
      obtain ⟨next,first⟩ := move inv here r (m := m) ok step
      rw [here.active]
      exact ⟨next, same, (classify_sound typ _).trans first⟩

#print axioms Invariant.steps
#print axioms Invariant.step1
#print axioms Invariant.hash
end Alias29.U2752.SignerLog.HT3Build
