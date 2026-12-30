import SignLogToHT22752
import SignSavedPath

/-! A scan with the saved path projection already supplies both prerequisites
of the HT3 walk. Recover the cached records and the path table at HT2. -/

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {tree entry s t : MachineState} {h : Hash} {n k : ℕ}
    {mark : Mark} {p : Place} {a : BitVec 256} {st : St}

local notation "pathInv" => withMemory entry h (SavedPath.projection tree)

/-- Both the decoded state and HT2 entry still contain the selected tree's 822
saved records and seven path tables. The history and limit words remain valid. -/
theorem Live'.saved_to_ht2 (live : Live' entry h mark pathInv (n+1) (k+1) st s)
    (select : Phys.selectPhys mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p) :
    ∃ u v j c, Steps image t j c v ∧ j ≤ 5833 ∧ c ≤ 6058 ∧
      HT2Entry entry h st s u v n k a p ∧ SavedPath.Data tree u ∧ SavedPath.Data tree v ∧
      Bitmap.inv st.1 (Bitmap.mem v) ∧ Coordinates.Limits v := by
  have data : SavedPath.Data tree s := SavedPath.projected.mp live.1.tables.2
  obtain ⟨u,v,j,c,run,len,cap,hit⟩ := live.to_ht2 select pay data.children data.table.top
  have kept := hit.decoded.saved data
  exact ⟨u,v,j,c,run,len,cap,hit,kept,hit.output.saved kept,
    hit.records live (records_withMemory _ _ _)⟩

/-- With the saved path projection, only the charge and a continuation at a
reachable HT2 entry are required for the paid branch. -/
theorem paidOnly_of_saved {loop : PaidLoop St (BitVec 256)}
    (rest : ∀ n k st s, Live' entry h mark pathInv (n+1) (k+1) st s →
      let i := 2^25 - (n+1)
      let a := h (SaltWire.index entry h i)
      ∀ p, Phys.selectPhys mark st.1 a = some p → 1 ≤ loop.charge n k st a ∧
        ∀ t, Paying s t i a p → ∀ u v j c, Steps image t j c v → j ≤ 5833 → c ≤ 6058 →
          HT2Entry entry h st s u v n k a p → SavedPath.Data tree u → SavedPath.Data tree v →
          Bitmap.inv st.1 (Bitmap.mem v) → Coordinates.Limits v →
          Piece image h (after' entry h mark pathInv n k (loop.visit n k st a)) v (loop.charge n k st a - 1)) :
    PaidOnly' entry h mark pathInv loop := by
  intro n k st s live i a p selected
  obtain ⟨fee,tail⟩ := rest n k st s live p selected
  refine ⟨fee, ?_⟩
  intro t pay
  obtain ⟨u,v,j,c,run,len,cap,hit,dec,data,bitmap,limits⟩ := live.saved_to_ht2 selected pay
  obtain ⟨_,done⟩ := tail t pay u v j c run len cap hit dec data bitmap limits
  exact ⟨_, .steps run done⟩

#print axioms Live'.saved_to_ht2
#print axioms paidOnly_of_saved
end Alias29.U2752.SignerLog.Scan
