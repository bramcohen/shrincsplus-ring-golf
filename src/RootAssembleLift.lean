import RootGainRate
import RootGainNum
namespace Short2755.Primary.RootGame.Assemble
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
variable {I S J K : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype K] [DecidableEq J]
def extend (μ : Law S) (κ : S → Law I) : Law (S × I) where
 wt si := μ.wt si.1 * (κ si.1).wt si.2
 pos si := mul_nonneg (μ.pos _) ((κ _).pos _)
 unit := by
  rw [Fintype.sum_prod_type]
  simp only [←mul_sum,Law.unit,mul_one]
def projects (α : Law I) (μ : Law S) (π : I → S) :=
 ∀ f : S → ℚ, α.ev (fun i => f (π i)) = μ.ev f
def pull (x : J → S → ℚ) (π : I → S) (j : J) (i : I) := x j (π i)
variable {α : Law I} {μ : Law S} {π : I → S} {L : Distinct.Layout J K} {w : Row}
end
end Short2755.Primary.RootGame.Assemble
