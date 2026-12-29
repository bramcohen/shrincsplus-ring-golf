import SignLogLinear2752

/-! See docs/reduction/SignLogOfferEnter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open PathWindow (Quiet)
open TargetStages (stop)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

abbrev Blocks := List (Word × List (BitVec 32))

def Placed (im : Image) : Blocks → Prop
  | [] => True
  | (p,xs)::bs => CodeAt im p xs ∧ Placed im bs

def lookup (pc : Word) : Blocks → Option (BitVec 32)
  | [] => none
  | (p,xs)::bs =>
    let j := (pc.toNat - p.toNat) / 4
    if pc = p + BitVec.ofNat 64 (4*j) ∧ j < xs.length then xs[j]? else lookup pc bs

def nextPC (ok : Word → Bool) (pc : Word) : Micro → Bool
  | .alu .. | .load .. | .store .. => ok (pc+4)
  | .branch _ _ _ off => ok (pc+off) && ok (pc+4)
  | .jal _ off => ok (pc+off)
  | .jalr .. => false

def test (bs : Blocks) : ℕ → Word → Bool
  | 0, _ => true
  | n+1, p =>
    decide (0x3000 ≤ p.toNat ∧ p.toNat < 0x6000) &&
    (lookup p bs).any fun w => (decodeInstruction w).any fun i =>
      (classify i).any (nextPC (test bs n) p)

variable {s t : MachineState} {bs : Blocks} {im old : Image} {n c k : ℕ}

theorem fetched {w : BitVec 32} (code : Placed im bs) (word : lookup s.pc bs = some w) :
    fetch im s = decodeInstruction w := by
  induction bs with
  | nil => cases word
  | cons a bs ih =>
    rcases a with ⟨p,xs⟩
    rw [Placed] at code
    simp only [lookup] at word
    split at word
    next good => exact CodeAt.fetch_at code.1 _ _ word s good.1
    next => exact ih code.2 word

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

theorem transfer (l : Layer) (src : Placed old bs) (dst : Placed im bs)
    (check : test bs k s.pc) (run : Steps old s n c t) (bound : n ≤ k) :
    Steps im s n c t ∧ Quiet im (stop l) s t n := by
  induction run generalizing k with
  | refl => exact ⟨.refl _,.refl⟩
  | @step s u t i n c op step rest ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [test,Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨band,pass⟩ := check
      have go : ¬ stop l s := by
        rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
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

end Alias29.U2752.SignerLog.Scan.Walk
