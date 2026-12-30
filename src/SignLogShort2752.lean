import SignLogWalk2752

/-! See docs/reduction/SignLogOfferEnter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan.Attached (Layer)
open PathWindow (Quiet)
open TargetStages (stop)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def short (bs : Blocks) : ℕ → Word → Bool
  | 0, _ => true
  | n+1, p =>
    decide (0x2060 ≤ p.toNat ∧ p.toNat < 0x6000) &&
    (lookup p bs).any fun w => (decodeInstruction w).any fun i =>
      if n = 0 then true else (classify i).any (nextPC (short bs n) p)

variable {s t : MachineState} {bs : Blocks} {im old : Image} {n c k : ℕ}

private theorem advance_short {m : Micro} {f : Word → Bool}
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

theorem shorter (l : Layer) (src : Placed old bs) (dst : Placed im bs)
    (check : short bs k s.pc) (run : Steps old s n c t) (bound : n ≤ k) :
    Steps im s n c t ∧ Quiet im (stop l) s t n := by
  induction run generalizing k with
  | refl => exact ⟨.refl _,.refl⟩
  | @step s u t i n c op step rest ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [short,Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨band,pass⟩ := check
      have go : ¬ stop l s := by
        rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
      cases word : lookup s.pc bs with
      | none => simp [word] at pass
      | some w =>
        have read := fetched src word
        have op' := (fetched dst word).trans (read.symm.trans op)
        rw [word,Option.any_some,← read,op,Option.any_some] at pass
        have next : short bs k u.pc := by
          by_cases h : k = 0
          · subst k
            rfl
          rw [if_neg h] at pass
          cases cls : classify i with
          | none => simp [cls] at pass
          | some m =>
            rw [cls] at pass
            rw [classify_sound cls] at step
            exact advance_short (m := m) pass step
        obtain ⟨path,q⟩ := ih next (by omega)
        exact ⟨.step op' step path,.step go op' step q⟩

theorem remove {u : MachineState} {m d j : ℕ}
    (pre : Steps im s n c u) (all : Steps im s m d t) (length : m = n + j) :
    ∃ cost, Steps im u j cost t := by
  induction pre generalizing m d with
  | refl =>
    rw [Nat.zero_add] at length
    subst m
    exact ⟨_,all⟩
  | @step s v u i n c op step rest ih =>
    cases all with
    | refl => omega
    | step read act tail =>
      rw [op] at read
      cases read
      rw [step] at act
      cases act
      exact ih tail (by omega)

end Alias29.U2752.SignerLog.Scan.Walk
