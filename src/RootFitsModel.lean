import RootFitsPayload
namespace Short2755.Primary.RootGame.FitsCert
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset Distinct
open ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {I J K A B : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype K]
 [Fintype A] [Fintype B]
def push [DecidableEq B] [Nonempty A] (m : A → B) : Law B where
 wt b := umean A fun a => if m a = b then 1 else 0
 pos b := umean_nonneg (fun _ => by split <;> norm_num)
 unit := by
  unfold umean
  rw [←sum_div,sum_comm]
  simp [Fintype.card_ne_zero]
variable (L : Layout J K) (r : Row)
end
end Short2755.Primary.RootGame.FitsCert
