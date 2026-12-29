import SignLogBootSeed2752
import SignLogIssue2752
import SignLogSavedProgress2752
import SignLogActualCover2752

/-! See docs/reduction/SignLogBootCover2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Log (LOG)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.SignRows (Stages AddressStages)
open Uniform2752.Digest (Mark)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {sk : SecretKey} {m : Message} {entry s v tree : MachineState}
    {h : Hash} {mark : Mark} {inv : Invariant} {a b c : ℕ}

theorem Issue.at_entry
    (agree : AtEntry entry h mark inv fun n _ _ p w =>
      Issue.Agreement h w v (saltAt entry h n) (answerAt entry h n) p b) :
    AtEntry entry h mark inv fun n _ _ p w =>
      paidResult entry h v n p = Sum.inr () → Succeeds image h w b := by
  intro n k st z live d p sel t pay u w j cost run hj hc hit ok
  have same := agree n k st z live p sel t pay u w j cost run hj hc hit
  rw [paidResult,AddressStages.visit,Stages.compose_eval] at ok
  obtain ⟨x,y,z',out⟩ := Issue.flags _ ok
  obtain ⟨last,limit⟩ := same x y z'
  apply (Issue.chain_link h w).success _ limit
  apply Issue.succeeds
  rw [last.issued_eq]
  exact Issue.owner_issue (v := v) (r := saltAt entry h n) (a := answerAt entry h n)
    (p := p) out

theorem front_of_resume (start : Started sk m h (firstScan s))
    (budget : frontSteps sk m h ≤ a) (d : FirstResume (tailEntry sk m) h mark s)
    (zero : s.getMem LOG = 0) (saved : SavedPath.Data tree s) :
    Front sk m h mark (scanMemory (tailEntry sk m) h tree) (firstScan s) a :=
  ⟨start,budget,records_withMemory _ _ _,(first_link d zero saved).2⟩

local notation "invS" => scanMemory entry h tree

theorem counted_paths
    (clean : AtEntry entry h mark invS fun n _ _ p _ =>
      Reached h ((program v).S (saltAt entry h n) (answerAt entry h n)) p)
    (agree : AtEntry entry h mark invS fun n _ _ p w =>
      Issue.Agreement h w v (saltAt entry h n) (answerAt entry h n) p b)
    (retry : AtEntry entry h mark invS fun n k st p w =>
      ∀ stage, paidResult entry h v n p = Sum.inl stage → 0 < n → 0 < k →
        ∃ t y, ExitLink image h w t b ∧ Live' entry h mark invS n k y t ∧
          y.1 = (p,stage)::st.1) :
    LowerPaths entry h mark invS v b :=
  splitPaths (saved_tables (tree := tree)) clean (Issue.at_entry agree) retry

theorem counted_gaveUp (start : Started sk m h v)
    (prefixRun : ExitLink image h (tailEntry sk m) s c)
    (d : Counted (tailEntry sk m) mark s) (zero : s.getMem LOG = 0)
    (saved : SavedPath.Data tree s) (budget : c + 3647 ≤ a)
    (lower : LowerPaths (tailEntry sk m) h mark (scanMemory (tailEntry sk m) h tree) v b)
    (room : Room a b) (miss : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none) :
    RetryPrefix.gaveUp (jobPhys mark (visit sk m)) m (tailEntry sk m) (2^25) 26 h = true := by
  obtain ⟨w,link,live⟩ := from_counts prefixRun d zero saved budget
  have record : Records (scanMemory (tailEntry sk m) h tree) := records_withMemory _ _ _
  apply (RetryPrefix.gaveUp_iff _ _ _ _ _ _).2
  by_contra no
  have ok : WillIssue (tailEntry sk m) h m mark (visit sk m) (2^25) 26 [] :=
    Bool.eq_false_iff.mpr no
  have done := issue_fuel record (tailLoaded sk m) (lower.paid start record) live ok
  have actual : Succeeds image h (tailEntry sk m) CYCLE_LIMIT := link.success done room
  exact (sub.run_output_eq_none_iff h .sign (sk,m)).mp miss (actual CYCLE_LIMIT le_rfl)

end
end Alias29.U2752.SignerLog.Scan.TargetStages
