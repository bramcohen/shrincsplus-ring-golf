import SignLogWalk2752
import SignLogPackPrefix2752
import SignOwnerOfferCode

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.SignerLog.Scan.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Walk (Blocks lookup nextPC Placed fetched)
open PathWindow (Quiet)

def test (bs : Blocks) : ℕ → Word → Bool
  | 0, _ => true
  | n+1, p =>
    decide (0x136d ≤ p.toNat ∧ p.toNat < 0x8ce8) &&
    (lookup p bs).any fun w => (decodeInstruction w).any fun i =>
      (classify i).any (nextPC (test bs n) p)

variable {s t : MachineState} {bs : Blocks} {im old : Image} {n c k : ℕ}

private theorem advance {m : Micro} {f : Word → Bool}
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

theorem transfer (src : Placed old bs) (dst : Placed im bs)
    (check : test bs k s.pc) (run : Steps old s n c t) (bound : n ≤ k) :
    Steps im s n c t ∧ Quiet im ownerStop s t n := by
  induction run generalizing k with
  | refl => exact ⟨.refl _,.refl⟩
  | @step s u t i n c op step rest ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [test,Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨band,pass⟩ := check
      have go : ¬ ownerStop s := by
        rintro (e|e) <;> rw [e] at band <;> exact absurd band (by decide)
      cases word : lookup s.pc bs with
      | none => simp [word] at pass
      | some w =>
        have read := fetched src word
        have op' := (fetched dst word).trans (read.symm.trans op)
        rw [word,Option.any_some,← read,op,Option.any_some] at pass
        have next : test bs k u.pc := by
          cases cls : classify i with
          | none => simp [cls] at pass
          | some m =>
            rw [cls] at pass
            rw [classify_sound cls] at step
            exact advance (m := m) pass step
        obtain ⟨path,q⟩ := ih next (by omega)
        exact ⟨.step op' step path,.step go op' step q⟩

end Alias29.U2752.SignerLog.Scan.OwnerWalk
