import SignLogCapChildSharedTable2752
import SignLogCapChildNamedCells2752

/-! See docs/reduction/SignLogCapChildSharedEntry2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Alias29.U2752.SignerLog.Scan.TargetStages (launch)
open OracleComp
open Alias29.Shortage (Ans)
open Uniform2752.GiveUp.LogRows (R place extend_out outside)
open Uniform2752.Asked (projected restrict_eval)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
variable {D : Finset Query} {p : Place}

theorem launchInstalled (sk : SecretKey) (m : Message) (u : D → Ans) (v : R D 0 p → Ans) :
    evalWithAnswerFn (Alias29.Contest.extend D ∅ ((place (R D 0 p)).install u v)) (launch sk m) =
      evalWithAnswerFn (Alias29.Contest.extend D ∅ u) (launch sk m) := by
  rw [launch,restrict_eval,restrict_eval]
  suffices eq : projected Alias29.U2752.SignerLog.Scan.TargetStages.common (Alias29.Contest.extend D ∅ ((place (R D 0 p)).install u v)) =
      projected Alias29.U2752.SignerLog.Scan.TargetStages.common (Alias29.Contest.extend D ∅ u) by rw [eq]
  funext q
  unfold projected
  split
  next hit =>
    have away : outside D 0 p q := by
      intro j eq
      have row := j.property.2.1
      rw [eq,hit.2] at row
      cases row
    exact extend_out (i := 0) u v away
  next => rfl

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
