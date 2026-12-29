import SignLogHT2Progress2752

/-! Separate the query proof, the successful exit and the resumption
proof at the same physical entry. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def AtEntry (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (Q : ℕ → ℕ → St → Place → MachineState → Prop) : Prop :=
  ∀ n k st s, Live' entry h mark inv (n+1) (k+1) st s →
    let a := answerAt entry h n
    ∀ p, selectPhys mark st.1 a = some p →
      ∀ t, Paying s t (2^25 - (n+1)) a p → ∀ u w j c,
        Steps image t j c w → j ≤ 5833 → c ≤ 6058 → HT2Entry entry h st s u w n k a p →
        Q n k st p w

def paidResult (entry : MachineState) (h : Hash) (v : MachineState) (n : ℕ) (p : Place) :=
  evalWithAnswerFn h ((program v).visit (saltAt entry h n) (answerAt entry h n) p)

variable {entry v : MachineState} {h : Hash} {mark : Mark} {inv : Invariant} {b : ℕ}

theorem splitPaths
    (tables : ∀ n k st s, Live' entry h mark inv (n+1) (k+1) st s →
      ∀ p, selectPhys mark st.1 (answerAt entry h n) = some p → HT3.Children s ∧ HT3.Table s)
    (clean : AtEntry entry h mark inv fun n _ _ p _ =>
      Reached h ((program v).S (saltAt entry h n) (answerAt entry h n)) p)
    (issue : AtEntry entry h mark inv fun n _ _ p w =>
      paidResult entry h v n p = Sum.inr () → Succeeds image h w b)
    (retry : AtEntry entry h mark inv fun n k st p w =>
      ∀ stage, paidResult entry h v n p = Sum.inl stage → 0 < n → 0 < k →
        ∃ t y, ExitLink image h w t b ∧ Live' entry h mark inv n k y t ∧
          y.1 = (p,stage)::st.1) :
    LowerPaths entry h mark inv v b := by
  intro n k st s live a sa p sel
  obtain ⟨heap,table⟩ := tables n k st s live p sel
  refine ⟨heap,table,?_⟩
  intro t pay u w j c run hj hc hit
  refine ⟨clean n k st s live p sel t pay u w j c run hj hc hit,?_⟩
  change progress entry h mark inv n k st.1 p w b (paidResult entry h v n p)
  cases e : paidResult entry h v n p with
  | inr val =>
    cases val
    exact issue n k st s live p sel t pay u w j c run hj hc hit e
  | inl stage => exact retry n k st s live p sel t pay u w j c run hj hc hit stage e

#print axioms splitPaths
end
end Alias29.U2752.SignerLog.Scan.TargetStages
