import SignLogRequest2752
import SignLogBootHigh2752
import SignLogBootTop2752

/-! See docs/reduction/SignLogHigh2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Top (root scanFull)
open Alias29.Images.FieldTree (Node)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.GiveUp.Phys (selectPhys jobPhys)
open Uniform2752.Asked (calls)
open Uniform2752.Digest (Mark)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] Alias29.Contest.SaltWire.index

variable {entry tree v : MachineState} {h : Hash} {mark : Mark} {a b : ℕ}
    {sk : SecretKey} {m : Message}

def RequestPaths (entry : MachineState) (h : Hash) (mark : Mark) (tree v : MachineState)
    (b : ℕ) : Prop :=
  ∀ n k st s, Live' entry h mark (scanMemoryPlus entry h tree) (n+1) (k+1) st s →
    let ans := answerAt entry h n
    let sa := saltAt entry h n
    ∀ p, selectPhys mark st.1 ans = some p →
      ∀ t, Paying s t (2^25 - (n+1)) ans p → ∀ u w j c,
        Steps image t j c w → j ≤ 5833 → c ≤ 6058 → HT2Entry entry h st s u w n k ans p →
        Attached.Route.Request retryExtra s u p n k .ht2 w →
        Reached h ((program v).S sa ans) p ∧
        progress entry h mark (scanMemoryPlus entry h tree) n k st.1 p w b
          (paidResult entry h v n p)

theorem RequestPaths.paid (rest : RequestPaths (tailEntry sk m) h mark tree v b)
    (start : Started sk m h v) :
    PaidProgress (tailEntry sk m) h mark (scanMemoryPlus (tailEntry sk m) h tree)
      (visit sk m) (6222+b) := by
  intro n k st s live p sel
  have record : Records (scanMemoryPlus (tailEntry sk m) h tree) := records_withMemory _ _ _
  obtain ⟨t,front,pay⟩ := pay_link live record sel
  obtain ⟨u,w,j,c,run,hj,hc,hit,req⟩ := request_run (sk,m) live (initial_sign_eq _) sel pay
  obtain ⟨clean,paid⟩ := rest n k st s live p sel t pay u w j c run hj hc hit req
  rw [start.visit_eq clean]
  exact progress.prepend (front.trans (ExitLink.steps run)) paid (by omega)

theorem actual_of_requests (room : Room a b)
    (work : ∀ (h : Hash) (p : Node × Node), evalWithAnswerFn h (root scanFull sk) = some p →
      TopReturn sk m h (Signer.TopTokens.mark p) a ∧
      SeedWords (tailEntry sk m) (topRun sk m h).1 ∧
      (∀ q ∈ calls h (startup sk m), common q) ∧
      RequestPaths (tailEntry sk m) h (Signer.TopTokens.mark p) (topRun sk m h).1
        (evalWithAnswerFn h (startup sk m)) b) :
    ActualCover sk m := by
  intro h p pair miss
  obtain ⟨hit,words,clean,rest⟩ := work h p pair
  have start : Started sk m h (evalWithAnswerFn h (startup sk m)) := ⟨clean,rfl⟩
  obtain ⟨u,j,c,hj,_,run,counted,zero,saved,low⟩ := selected_frame_both hit.chosen words hit.log
  have initial : BeforeSeed (tailEntry sk m) (tailEntry sk m) := by
    rw [show tailEntry sk m = initialState images2752 .sign (sk,m) from initial_sign_eq (sk,m)]
    exact BeforeSeed.initial (sk,m)
  obtain ⟨w,last,live⟩ := counted_plus counted initial zero saved low h
  have budget := hit.budget
  have link : ExitLink image h (tailEntry sk m) w a :=
    (((top_link hit).trans (ExitLink.steps run)).trans last).weaken (by omega)
  have record : Records (scanMemoryPlus (tailEntry sk m) h (topRun sk m h).1) :=
    records_withMemory _ _ _
  apply (RetryPrefix.gaveUp_iff _ _ _ _ _ _).2
  by_contra no
  have ok : WillIssue (tailEntry sk m) h m (Signer.TopTokens.mark p) (visit sk m) (2^25) 26 [] :=
    Bool.eq_false_iff.mpr no
  have done := issue_fuel record (tailLoaded sk m) (rest.paid start) live ok
  have actual : Succeeds image h (tailEntry sk m) CYCLE_LIMIT := link.success done room
  exact (sub.run_output_eq_none_iff h .sign (sk,m)).mp miss (actual CYCLE_LIMIT le_rfl)

end
end Alias29.U2752.SignerLog.Scan.TargetStages
