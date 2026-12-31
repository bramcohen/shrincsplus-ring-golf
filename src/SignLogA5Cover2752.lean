import SignLogCapTail2752
import SignLogIndexedBoot2752
import SignLogA5Stopped2752

/-! Apply the stopped-driver constructor to SignLogA5Fuel2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open SignerLog (sub)
open SignerLog.Scan.TargetStages (visit)
open Uniform2752.GiveUp.Phys.LogCapTail (CapActualCover)
set_option autoImplicit false
set_option maxRecDepth 20000

theorem actualCoverOfReturned {sk : SecretKey} {m : Message}
    (found : ∀ (h : Hash) (p : Node × Node),
      evalWithAnswerFn h (root scanFull sk) = some p →
      ∃ tree, BootProof.Returned sk m h p tree) :
    CapActualCover sub visit sk m := by
  apply CapActualCover.ofStopped
  intro h p pair miss
  obtain ⟨tree,ret⟩ := found h p pair
  exact ret.stops pair miss

#print axioms actualCoverOfReturned
end Alias29.U2752.LogCap
