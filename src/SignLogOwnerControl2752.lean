import SignLogPackControl2752

/-! Owner path and division control. See SignLogOwnerReturn2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1600000

def pathPC (p : Word) : Bool := decide (
  (0x71a4 ≤ p.toNat ∧ p.toNat < 0x7244) ∨
  (0x725c ≤ p.toNat ∧ p.toNat < 0x72fc) ∨
  (0x7314 ≤ p.toNat ∧ p.toNat < 0x74ac))
def divPC (p : Word) : Bool := decide (0x151c ≤ p.toNat ∧ p.toNat < 0x1564)
def flow (p q : Word) : Bool := pathPC q || (divPC p && divPC q) || q == 0x136c

def Here (s : MachineState) : Prop :=
  pathPC s.pc = true ∨ (divPC s.pc = true ∧ pathPC (Pack.ret (s.getReg .x1)) = true)

def Next (s : MachineState) := Here s ∨ Pack.Safe s ∨ s.pc = 0x136c

def allowed (p : Word) : Micro → Bool
  | .alu rd .. | .load _ rd .. => (rd != .x1 || !divPC p) && flow p (p+4)
  | .store .. => flow p (p+4)
  | .branch _ _ _ off => flow p (p+4) && flow p (p+off)
  | .jal rd off =>
    (rd == .x0 && flow p (p+off)) ||
    (rd == .x1 && ((divPC (p+off) && pathPC (Pack.ret (p+4))) ||
      (p == 0x74a8 && p+off == 0x621c)))
  | .jalr rd rs off => rd == .x0 && rs == .x1 && off == 0 && divPC p

variable {s t : MachineState} {p : Word}

theorem Here.back (ok : Here s) (div : divPC s.pc = true) :
    pathPC (Pack.ret (s.getReg .x1)) = true := by
  rcases ok with main | aux
  · simp only [divPC,pathPC,decide_eq_true_eq] at div main
    omega
  · exact aux.2

theorem Here.move (ok : Here s) (go : flow s.pc p = true)
    (pc : t.pc = p) (keep : divPC s.pc = true → t.getReg .x1 = s.getReg .x1) : Next t := by
  simp only [flow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at go
  rcases go with (main|⟨a,b⟩)|reject
  · exact Or.inl (Or.inl (pc.symm ▸ main))
  · exact Or.inl (Or.inr ⟨pc.symm ▸ b,by rw [keep a]; exact ok.back a⟩)
  · exact Or.inr (Or.inr (pc.trans reject))

theorem Here.put (ok : Here s) (r : Reg) (v : Word) (a : r ≠ .x1 ∨ divPC s.pc = false)
    (go : flow s.pc p = true) : Next ((s.setReg r v).setPC p) := by
  apply ok.move go rfl
  intro div
  have ne := a.resolve_right (by simp [div])
  cases r <;> first | exact absurd rfl ne | rfl

theorem Here.next {m : Micro} (ok : Here s) (check : allowed s.pc m = true)
    (step : m.exec s = some t) : Next t := by
  cases m <;> simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, bne_iff_ne, Micro.exec] at check step
  case alu r op a b =>
    cases step
    exact ok.put _ _ check.1 check.2
  case load k rd rs off =>
    split at step <;> cases step
    exact ok.put _ _ check.1 check.2
  case store k a b off =>
    split at step <;> cases step
    apply ok.move check rfl
    intro _
    cases k <;> rfl
  case branch op a b off =>
    cases step
    split
    · exact ok.move check.2 rfl (fun _ => rfl)
    · exact ok.move check.1 rfl (fun _ => rfl)
  case jal rd off =>
    cases step
    rcases check with ⟨rfl,go⟩ | ⟨rfl,⟨call,back⟩|⟨a,b⟩⟩
    · exact ok.move go rfl (fun _ => rfl)
    · exact Or.inl (Or.inr ⟨call,back⟩)
    · right
      left
      rw [b,a]
      exact ⟨rfl,rfl,fun d => absurd d (show ¬ Pack.digit 0x621c = true by decide)⟩
  case jalr rd rs off =>
    cases step
    rcases check with ⟨⟨⟨rfl,rfl⟩,rfl⟩,hi⟩
    exact Or.inl (Or.inl (ok.back hi))

#print axioms Here.back
#print axioms Here.move
#print axioms Here.put
#print axioms Here.next
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
