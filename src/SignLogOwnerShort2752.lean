import SignLogShort2752

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def ownerCheck (bs : Blocks) : ℕ → Word → Bool
  | 0, _ => true
  | n+1, p =>
    (lookup p bs).any fun w => (decodeInstruction w).any fun i =>
      if n = 0 then true else (classify i).any (nextPC (ownerCheck bs n) p)

variable {s t : MachineState} {bs : Blocks} {im old : Image} {n c k : ℕ}

private theorem advanceOwner {m : Micro} {f : Word → Bool}
    (ok : nextPC f s.pc m) (step : m.exec s = some t) : f t.pc := by
  cases m <;> simp only [nextPC,Bool.and_eq_true] at ok <;>
    simp only [Micro.exec,Option.some.injEq] at step
  case alu => subst t; exact ok
  case load => split at step <;> cases step; exact ok
  case store => split at step <;> cases step; exact ok
  case branch =>
    subst t
    split
    · exact ok.1
    · exact ok.2
  case jal => subst t; exact ok
  case jalr => contradiction

theorem ownerSteps (src : Placed old bs) (dst : Placed im bs)
    (check : ownerCheck bs k s.pc) (run : Steps old s n c t) (bound : n ≤ k) :
    Steps im s n c t := by
  induction run generalizing k with
  | refl => exact .refl _
  | @step s u t i n c op step rest ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [ownerCheck] at check
      cases word : lookup s.pc bs with
      | none => simp [word] at check
      | some w =>
        have read := fetched src word
        have op' := (fetched dst word).trans (read.symm.trans op)
        rw [word,Option.any_some,← read,op,Option.any_some] at check
        have next : ownerCheck bs k u.pc := by
          by_cases h : k = 0
          · subst k
            rfl
          rw [if_neg h] at check
          cases cls : classify i with
          | none => simp [cls] at check
          | some m =>
            rw [cls] at check
            rw [classify_sound cls] at step
            exact advanceOwner (m := m) check step
        exact .step op' step (ih next (by omega))

#print axioms ownerSteps
end Alias29.U2752.SignerLog.Scan.Walk
