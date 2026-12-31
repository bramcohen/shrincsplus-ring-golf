import SignLogSplitProgress2752

/-! Recover the saved path data on both sides of the decoder and walk. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {tree entry : MachineState} {h : Hash} {mark : Mark}
local notation "savedInv" => withMemory entry h (SavedPath.projection tree)

theorem saved_tables (n k : ℕ) (st : St) (s : MachineState)
    (live : Live' entry h mark savedInv (n+1) (k+1) st s)
    (p : Place) (_ : selectPhys mark st.1 (answerAt entry h n) = some p) :
    HT3.Children s ∧ HT3.Table s := by
  have data : SavedPath.Data tree s := SavedPath.projected.mp live.1.tables.2
  exact ⟨data.children,data.table.top⟩

theorem saved_entry {Q : ℕ → ℕ → St → Place → MachineState → Prop}
    (rest : ∀ n k st s, Live' entry h mark savedInv (n+1) (k+1) st s →
      let a := answerAt entry h n
      ∀ p, selectPhys mark st.1 a = some p →
        ∀ t, Paying s t (2^25 - (n+1)) a p → ∀ u w j c,
          Steps image t j c w → j ≤ 5833 → c ≤ 6058 → HT2Entry entry h st s u w n k a p →
          SavedPath.Data tree u → SavedPath.Data tree w →
          Bitmap.inv st.1 (Bitmap.mem w) → Coordinates.Limits w → Q n k st p w) :
    AtEntry entry h mark savedInv Q := by
  intro n k st s live a p sel t pay u w j c run hj hc hit
  have data : SavedPath.Data tree s := SavedPath.projected.mp live.1.tables.2
  have dec := hit.decoded.saved data
  have kept := hit.output.saved dec
  obtain ⟨bm,lim⟩ := hit.records live (records_withMemory _ _ _)
  exact rest n k st s live p sel t pay u w j c run hj hc hit dec kept bm lim

#print axioms saved_tables
#print axioms saved_entry
end Alias29.U2752.SignerLog.Scan.TargetStages
