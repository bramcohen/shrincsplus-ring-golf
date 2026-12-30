import Alias29Reloc

/-! Local control invariant of the packer. See SignLogPackControl2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1200000

def inside (p : Word) : Bool := decide (0x621c ≤ p.toNat ∧ p.toNat < 0x69cc)
def digit (p : Word) : Bool := decide (0x68e4 ≤ p.toNat)
def ret (p : Word) := (p + 0) &&& ~~~1#64
def mainPC (p : Word) : Bool := inside p && !digit p
def flow (p q : Word) : Bool := inside q && (!digit q || digit p)

structure Safe (s : MachineState) : Prop where
  pc : inside s.pc = true
  link : s.getReg .x1 = 0x74ac
  back : digit s.pc = true → mainPC (ret (s.getReg .x31)) = true

def allowed (p : Word) : Micro → Bool
  | .alu rd .. | .load _ rd .. => rd != .x1 && rd != .x31 && flow p (p+4)
  | .store .. => flow p (p+4)
  | .branch _ _ _ off => flow p (p+4) && flow p (p+off)
  | .jal rd off =>
    (rd == .x0 && flow p (p+off)) ||
    (rd == .x31 && inside (p+off) && mainPC (ret (p+4)))
  | .jalr rd rs off =>
    rd == .x0 && off == 0 && (rs == .x1 || (rs == .x31 && digit p))

variable {s t : MachineState} {p : Word}

theorem Safe.move (ok : Safe s) (go : flow s.pc p = true)
    (pc : t.pc = p) (link : t.getReg .x1 = s.getReg .x1)
    (back : t.getReg .x31 = s.getReg .x31) : Safe t := by
  simp only [flow, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at go
  refine ⟨pc.symm ▸ go.1, link.trans ok.link, ?_⟩
  rw [pc,back]
  intro d
  exact ok.back (go.2.resolve_left (by simp [d]))

private theorem both (s : MachineState) (r : Reg) (v : Word)
    (a : r ≠ .x1) (b : r ≠ .x31) :
    (s.setReg r v).getReg .x1 = s.getReg .x1 ∧
    (s.setReg r v).getReg .x31 = s.getReg .x31 := by
  cases r <;> first | exact absurd rfl a | exact absurd rfl b | exact ⟨rfl,rfl⟩

theorem Safe.put (ok : Safe s) (r : Reg) (v : Word) (a : r ≠ .x1) (b : r ≠ .x31)
    (go : flow s.pc p = true) : Safe ((s.setReg r v).setPC p) :=
  ok.move go rfl (both s r v a b).1 (both s r v a b).2

#print axioms Safe.move
#print axioms both
#print axioms Safe.put
theorem Safe.next {m : Micro} (ok : Safe s) (check : allowed s.pc m = true)
    (step : m.exec s = some t) : Safe t ∨ t.pc = 0x74ac := by
  cases m <;> simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, Micro.exec] at check step
  case alu r op a b =>
    cases step
    exact Or.inl (ok.put _ _ check.1.1 check.1.2 check.2)
  case load k rd rs off =>
    split at step <;> cases step
    exact Or.inl (ok.put _ _ check.1.1 check.1.2 check.2)
  case store k a b off =>
    split at step <;> cases step
    left
    apply ok.move check
    all_goals cases k <;> rfl
  case branch op a b off =>
    cases step
    split
    · exact Or.inl (ok.move check.2 rfl rfl rfl)
    · exact Or.inl (ok.move check.1 rfl rfl rfl)
  case jal rd off =>
    cases step
    rcases check with ⟨rfl,go⟩ | ⟨⟨rfl,pc⟩,back⟩
    · exact Or.inl (ok.move go rfl rfl rfl)
    · exact Or.inl ⟨pc,ok.link,fun _ => back⟩
  case jalr rd rs off =>
    cases step
    rcases check with ⟨⟨rfl,rfl⟩,rfl | ⟨rfl,hi⟩⟩
    · right
      change ret (s.getReg .x1) = _
      rw [ok.link]
      rfl
    · have back := ok.back hi
      simp only [mainPC,Bool.and_eq_true,Bool.not_eq_true'] at back
      refine Or.inl ⟨back.1,ok.link,?_⟩
      intro bad
      change digit (ret (s.getReg .x31)) = true at bad
      rw [back.2] at bad
      contradiction

#print axioms Safe.next
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
