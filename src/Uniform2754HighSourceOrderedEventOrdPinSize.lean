import Uniform2754HighSourceOrderedEventOrdPinWindow

/-! Size induction hypothesis for shared charges. Every set of size
k+1 occurs once per possible deletion in the extension sum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α] (D : Finset α) (f : Finset α → ℝ)

def layerMass (k : ℕ) : ℝ := ∑ U ∈ D.powersetCard k, f U

def AddPin (ρ : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k < D.card →
    (∑ U ∈ D.powersetCard k, ∑ v ∈ D \ U, f (insert v U)) ≤
      ((k:ℝ) + 1) * ρ * layerMass D f k

/-- Charge two new pins at a time, aggregated over an entire layer.
An enlarged set has one representation per unordered pair of deletions. -/
def AddTwoPins (σ : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k + 2 ≤ D.card →
    (∑ U ∈ D.powersetCard k, ∑ V ∈ (D \ U).powersetCard 2, f (U ∪ V)) ≤
      (Nat.choose (k + 2) 2 : ℝ) * σ * layerMass D f k

/-- The same contraction target expressed directly in terms of masses. -/
def TwoStep (σ : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k + 2 ≤ D.card →
    layerMass D f (k + 2) ≤ σ * layerMass D f k

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
