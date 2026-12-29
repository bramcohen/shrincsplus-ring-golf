import SignLogCapBootFront2752
import SignLogRevealWindow2752

/-! See docs/reduction/SignLogIndexedBootProof2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.CapBootRange
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Direct (inside)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def windows : Direct.Windows :=
  [(0x1018,99),(0x1460,65)]

def helper (p : Word) : Bool := decide (0x1460 ≤ p.toNat)

def body (p : Word) : Bool := inside windows p && !helper p

def follows (p q : Word) : Bool :=
  body q || (helper p && inside windows q)

def allowed (p : Word) : Micro → Bool
  | .alu rd _ _ _ | .load _ rd _ _ => decide (rd ≠ .x1) && follows p (p+4)
  | .store .. => follows p (p+4)
  | .branch _ _ _ off => follows p (p+off) && follows p (p+4)
  | .jal rd off =>
    (decide (rd = .x0) && follows p (p+off)) ||
    (decide (rd = .x1) && inside windows (p+off) && body ((p+4) &&& ~~~1#64))
  | .jalr _ rs off => helper p && decide (rs = .x1 ∧ off = 0#64)

def checked (p : Word) (i : Instruction) := if isEcall i then true else (classify i).any (allowed p)

theorem validated : windows.all (Direct.valid checked) := by decide +kernel

def Inside (s : MachineState) : Prop :=
  inside windows s.pc ∧ (helper s.pc → body (s.getReg .x1 &&& ~~~1#64))

variable {s t u : MachineState} {p : Word}

theorem start (first : body s.pc) : Inside s := by
  rw [body,Bool.and_eq_true,Bool.not_eq_true'] at first
  exact ⟨first.1,fun h => by rw [first.2] at h; contradiction⟩

private theorem forward (link : helper s.pc → body (s.getReg .x1 &&& ~~~1#64))
    (go : follows s.pc p) (keep : u.getReg .x1 = s.getReg .x1) : Inside (u.setPC p) := by
  simp only [follows,Bool.or_eq_true,Bool.and_eq_true] at go
  rcases go with h|⟨d,h⟩
  · exact start h
  · exact ⟨h,fun _ => by rw [MachineState.getReg_setPC,keep]; exact link d⟩

theorem move {m : Micro} (link : helper s.pc → body (s.getReg .x1 &&& ~~~1#64))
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
    · exact ⟨h,fun _ => ret⟩
  case jalr =>
    subst t
    obtain ⟨d,rfl,rfl⟩ := ok
    apply start
    change body ((s.getReg .x1 + 0#64) &&& ~~~1#64) = true
    rw [BitVec.add_zero]
    exact link d


open Alias29.U2752.LogCap (bootStop scanStop)
def either (s : MachineState) := bootStop s ∨ scanStop s

theorem reverse_fetch {i : Instruction} (h : inside windows s.pc)
    (op : fetch image s = some i) : checked s.pc i := by
  have clear : Clear s.pc := by
    have ok := validated
    rw [inside,List.any_eq_true] at h
    obtain ⟨w,mem,range⟩ := h
    rw [decide_eq_true_eq] at range
    have rule := List.all_eq_true.mp ok w mem
    rw [Direct.valid,Bool.and_eq_true,decide_eq_true_eq] at rule
    obtain ⟨⟨low,align,free⟩,_⟩ := rule
    let j := (s.pc.toNat - w.1)/4
    have index : Direct.offset w.1 + j = idx s.pc := by unfold Direct.offset idx j; omega
    unfold Clear
    rw [← index]
    exact free j (by unfold j; omega)
  rw [fetch_eq s (fun _ => clear)] at op
  exact (Direct.fetched validated h op).2

theorem ordinary {n c : ℕ} (first : Inside s) (run : Steps image s n c t) :
    PathWindow.Quiet image either s t n := by
  induction run with
  | refl => exact .refl
  | @step s u t i n c op step rest ih =>
    obtain ⟨here,link⟩ := first
    have go : ¬ either s := by
      unfold either bootStop scanStop
      rintro (e|e) <;> rw [e] at here <;> exact absurd here (by decide)
    have ok := reverse_fetch here op
    refine .step go op step (ih ?_)
    unfold checked at ok
    split at ok
    next e => exact absurd (isEcall_eq e) (ordinaryStep_ne_ecall step)
    next =>
      cases typ : classify i with
      | none => simp [typ] at ok
      | some m =>
        rw [typ] at ok
        rw [classify_sound typ] at step
        exact move (m := m) link ok step

#print axioms validated
#print axioms start
#print axioms move
#print axioms reverse_fetch
#print axioms ordinary
end Alias29.U2752.SignerLog.Scan.CapBootRange
