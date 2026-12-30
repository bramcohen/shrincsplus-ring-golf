import SignLogRevealWindow2752
import SignLogPackPrefix2752

/-! Ordinary execution from an owner stop until the next ECALL is
confined to 65 code words. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.OwnerExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Direct (inside Windows Test scan offset)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def valid (test : Test) (w : ℕ × ℕ) : Bool :=
  decide (0x1000 ≤ w.1 ∧ w.1 % 4 = 0) &&
    scan test w.1 ((image.code.drop (offset w.1)).take w.2)

variable {ws : Windows} {test : Test} {s t : MachineState} {i : Instruction}

private theorem scan_at {xs : List (BitVec 32)} {p j : ℕ} {w : BitVec 32}
    (ok : scan test p xs) (word : xs[j]? = some w) (dec : decodeInstruction w = some i) :
    test (BitVec.ofNat 64 (p+4*j)) i := by
  induction xs generalizing p j with
  | nil => simp at word
  | cons x xs ih =>
    rw [scan, Bool.and_eq_true] at ok
    cases j with
    | zero =>
      have e : x = w := Option.some.inj word
      subst x
      simpa only [dec, Option.any_some, Nat.mul_zero, Nat.add_zero] using ok.1
    | succ j =>
      rw [show p + 4 * (j+1) = p+4 + 4*j by omega]
      exact ih ok.2 word

theorem fetched (ok : ws.all (valid test)) (here : inside ws s.pc)
    (op : fetch image s = some i) : test s.pc i := by
  rw [inside,List.any_eq_true] at here
  obtain ⟨w,mem,range⟩ := here
  rw [decide_eq_true_eq] at range
  have h := List.all_eq_true.mp ok w mem
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨low,align⟩,cert⟩ := h
  have old := op
  unfold fetch at old
  split at old
  next good =>
    let j := (s.pc.toNat - w.1) / 4
    have bound : j < w.2 := by unfold j; omega
    have index : offset w.1 + j = idx s.pc := by unfold offset idx j; omega
    cases code : image.code[(s.pc.toNat - 0x1000) / 4]? with
    | none => simp [code] at old
    | some x =>
      rw [code] at old
      have word : ((image.code.drop (offset w.1)).take w.2)[j]? = some x := by
        rw [List.getElem?_take_of_lt bound,List.getElem?_drop,index]
        exact code
      have pass := scan_at cert word old
      rw [show w.1 + 4*j = s.pc.toNat by unfold j; omega,BitVec.ofNat_toNat] at pass
      exact pass
  next => cases old

def windows : Direct.Windows :=
  [(0x11cc,40),(0x1368,4),(0x1450,4),(0x3bd4,5),(0x8ce8,12)]

def helper (p : Word) : Bool := decide (0x3bd4 ≤ p.toNat ∧ p.toNat < 0x3be8)

def body (p : Word) : Bool := inside windows p && !helper p

def follows (p q : Word) : Bool :=
  body q || (helper p && inside windows q)

def allowed (p : Word) : Micro → Bool
  | .alu rd _ _ _ | .load _ rd _ _ => body (p+4) || (decide (rd ≠ .x3) && follows p (p+4))
  | .store .. => follows p (p+4)
  | .branch _ _ _ off => follows p (p+off) && follows p (p+4)
  | .jal rd off =>
    (decide (rd = .x0) && follows p (p+off)) ||
    (decide (rd = .x3) && inside windows (p+off) && body ((p+4) &&& ~~~1#64))
  | .jalr _ rs off => helper p && decide (rs = .x3 ∧ off = 0#64)

def checked (p : Word) (i : Instruction) := if isEcall i then true else (classify i).any (allowed p)

theorem validated : windows.all (valid checked) := by decide +kernel

def Inside (s : MachineState) : Prop :=
  inside windows s.pc ∧ (helper s.pc → body (s.getReg .x3 &&& ~~~1#64))

variable {u : MachineState} {p : Word}

theorem start (first : body s.pc) : Inside s := by
  rw [body,Bool.and_eq_true,Bool.not_eq_true'] at first
  exact ⟨first.1,fun h => by rw [first.2] at h; contradiction⟩

private theorem forward (link : helper s.pc → body (s.getReg .x3 &&& ~~~1#64))
    (go : follows s.pc p) (keep : u.getReg .x3 = s.getReg .x3) : Inside (u.setPC p) := by
  simp only [follows,Bool.or_eq_true,Bool.and_eq_true] at go
  rcases go with h|⟨d,h⟩
  · exact start h
  · exact ⟨h,fun _ => by rw [MachineState.getReg_setPC,keep]; exact link d⟩

theorem move {m : Micro} (link : helper s.pc → body (s.getReg .x3 &&& ~~~1#64))
    (ok : allowed s.pc m) (step : m.exec s = some t) : Inside t := by
  cases m <;> simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok <;>
    simp only [Micro.exec,Option.some.injEq] at step
  case alu =>
    subst t
    rcases ok with h|h
    · exact start h
    · exact forward link h.2 (MachineState.getReg_setReg_ne s _ _ _ h.1)
  case load =>
    split at step
    · cases step
      rcases ok with h|h
      · exact start h
      · exact forward link h.2 (MachineState.getReg_setReg_ne s _ _ _ h.1)
    · cases step
  case store k a b off =>
    split at step
    · cases step
      cases k <;> exact forward link ok rfl
    · cases step
  case branch =>
    subst t
    split
    · exact forward link ok.1 rfl
    · exact forward link ok.2 rfl
  case jal =>
    subst t
    rcases ok with ⟨rfl,h⟩|⟨⟨rfl,h⟩,ret⟩
    · exact forward link h rfl
    · exact ⟨h,fun _ => ret⟩
  case jalr =>
    subst t
    obtain ⟨d,rfl,rfl⟩ := ok
    apply start
    change body ((s.getReg .x3 + 0#64) &&& ~~~1#64) = true
    rw [BitVec.add_zero]
    exact link d



theorem closed (ok : Inside s) (op : fetch image s = some i) (step : ordinaryStep s i = some t) :
    Inside t := by
  have check := fetched validated ok.1 op
  unfold checked at check
  split at check
  next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
  next =>
    cases typ : classify i with
    | none => simp [typ] at check
    | some m =>
      rw [typ] at check
      rw [classify_sound typ] at step
      exact move (m := m) ok.2 check step

theorem stopped {n c : ℕ} (h : Hash) (run : Steps image s n c t)
    (final : ¬ inside windows t.pc) : Prefix image h ownerStop s t n := by
  have both : ¬ Inside s ∧ Prefix image h ownerStop s t n := by
    induction run with
    | refl => exact ⟨fun x => final x.1,Prefix.refl⟩
    | @step s u t i n c op step tail ih =>
      have next := ih final
      have outside : ¬ Inside s := fun a => next.1 (closed a op step)
      have avoid : ¬ ownerStop s := by
        intro stop
        apply outside
        apply start
        rcases stop with e|e <;> rw [e] <;> decide
      rw [Nat.add_comm n 1]
      exact ⟨outside,(Prefix.ordinary avoid op step).trans next.2⟩
  exact both.2

#print axioms scan_at
#print axioms fetched
#print axioms validated
#print axioms start
#print axioms forward
#print axioms move
#print axioms closed
#print axioms stopped
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.OwnerExit
