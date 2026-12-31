import SignLogBootCover2752
import SignLogResumeContinuation2752

/-! See SignLogCountedProgress2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Log (LOG)
open Alias29.U2752.Top (root scanFull)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

structure PaidChecks (entry : MachineState) (h : Hash) (mark : Mark)
    (tree v : MachineState) (b : ℕ) : Prop where
  clean : AtEntry entry h mark (scanMemory entry h tree) fun n _ _ p _ =>
    Reached h ((program v).S (saltAt entry h n) (answerAt entry h n)) p
  agree : AtEntry entry h mark (scanMemory entry h tree) fun n _ _ p w =>
    Issue.Agreement h w v (saltAt entry h n) (answerAt entry h n) p b
  fail : AtEntry entry h mark (scanMemory entry h tree) fun n k _ p w =>
    ∀ f, paidResult entry h v n p = Sum.inl f → 0 < n → 0 < k → FailurePrefix h w f b

theorem PaidChecks.lower {entry tree v : MachineState} {h : Hash} {mark : Mark} {b : ℕ}
    (checks : PaidChecks entry h mark tree v b) :
    LowerPaths entry h mark (scanMemory entry h tree) v b := by
  apply counted_paths checks.clean checks.agree
  intro n k st s live a p sel t pay u w j c run hj hc hit f failed hn hk
  have path := checks.fail n k st s live p sel t pay u w j c run hj hc hit f failed hn hk
  exact hit.resume_path (tree := tree) live path hn hk

def CountChecks (sk : SecretKey) (m : Message) : Prop :=
  ∀ h p, evalWithAnswerFn h (root scanFull sk) = some p →
    ∃ s tree v a b c, Started sk m h v ∧ ExitLink image h (tailEntry sk m) s c ∧
      Counted (tailEntry sk m) (Signer.TopTokens.mark p) s ∧ s.getMem LOG = 0 ∧
      SavedPath.Data tree s ∧ c + 3647 ≤ a ∧
      PaidChecks (tailEntry sk m) h (Signer.TopTokens.mark p) tree v b ∧ Room a b

theorem CountChecks.cover {sk : SecretKey} {m : Message} (d : CountChecks sk m) :
    ActualCover sk m := by
  intro h p pair miss
  obtain ⟨s,tree,v,a,b,c,start,link,info,zero,saved,cost,checks,room⟩ := d h p pair
  exact counted_gaveUp start link info zero saved cost checks.lower room miss

#print axioms PaidChecks.lower
#print axioms CountChecks.cover
end
end Alias29.U2752.SignerLog.Scan.TargetStages
