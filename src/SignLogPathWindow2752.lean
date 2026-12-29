import SignLogReveal2752

/-! See docs/reduction/SignLogPath2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Direct (inside)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def windows : Direct.Windows :=
  [(0x151c,18),(0x1c9c,51),(0x1e24,58),(0x1f88,51)]

def divider (p : Word) : Bool := decide (p.toNat < 0x1600)

def body (p : Word) : Bool := inside windows p && !divider p

def follows (p q : Word) : Bool :=
  (body q || inside revealWindows q) || (divider p && inside windows q)

def allowed (p : Word) : Micro → Bool
  | .alu rd _ _ _ | .load _ rd _ _ => decide (rd ≠ .x1) && follows p (p+4)
  | .store .. => follows p (p+4)
  | .branch _ _ _ off => follows p (p+off) && follows p (p+4)
  | .jal rd off =>
    (decide (rd = .x0) && follows p (p+off)) ||
    (decide (rd = .x1) && inside windows (p+off) && body ((p+4) &&& ~~~1#64))
  | .jalr _ rs off => divider p && decide (rs = .x1 ∧ off = 0#64)

def checked (p : Word) (i : Instruction) := (classify i).any (allowed p)

theorem validated : windows.all (Direct.valid checked) := by decide +kernel

def Inside (s : MachineState) : Prop :=
  (inside windows s.pc ∧ (divider s.pc → body (s.getReg .x1 &&& ~~~1#64))) ∨
    inside revealWindows s.pc

variable {s t u : MachineState} {p : Word}

theorem start (first : body s.pc) : Inside s := by
  rw [body,Bool.and_eq_true,Bool.not_eq_true'] at first
  exact .inl ⟨first.1,fun h => by rw [first.2] at h; contradiction⟩

private theorem forward (link : divider s.pc → body (s.getReg .x1 &&& ~~~1#64))
    (go : follows s.pc p) (keep : u.getReg .x1 = s.getReg .x1) : Inside (u.setPC p) := by
  simp only [follows,Bool.or_eq_true,Bool.and_eq_true] at go
  rcases go with (h|h)|⟨d,h⟩
  · exact start h
  · exact .inr h
  · exact .inl ⟨h,fun _ => by rw [MachineState.getReg_setPC,keep]; exact link d⟩

private theorem move {m : Micro} (link : divider s.pc → body (s.getReg .x1 &&& ~~~1#64))
    (ok : allowed s.pc m) (step : m.exec s = some t) : Inside t := by
  cases m <;> simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok <;>
    simp only [Micro.exec,Option.some.injEq] at step
  case alu =>
    subst t
    exact forward link ok.2 (MachineState.getReg_setReg_ne s _ _ _ ok.1)
  case load =>
    split at step
    · cases step
      exact forward link ok.2 (MachineState.getReg_setReg_ne s _ _ _ ok.1)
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
    · exact .inl ⟨h,fun _ => ret⟩
  case jalr =>
    subst t
    obtain ⟨d,rfl,rfl⟩ := ok
    apply start
    change body ((s.getReg .x1 + 0#64) &&& ~~~1#64) = true
    rw [BitVec.add_zero]
    exact link d

theorem transport {n c : ℕ} (first : Inside s) (run : Steps Signer.image s n c t) :
    Steps image s n c t := by
  induction run with
  | refl => exact .refl _
  | @step s u t i n c op step rest ih =>
    rcases first with ⟨here,link⟩ | here
    · obtain ⟨same,check⟩ := Direct.fetched validated here op
      refine .step (i := i) same step (ih ?_)
      unfold checked at check
      cases typ : classify i with
      | none => simp [typ] at check
      | some m =>
        rw [typ] at check
        rw [classify_sound typ] at step
        exact move (m := m) link check step
    · exact Direct.transport reveal_valid here (.step (i := i) op step rest)

end Alias29.U2752.SignerLog.Scan.PathWindow
