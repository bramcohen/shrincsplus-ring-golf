import Uniform2754HighSourceOrderedEventOrdPinSize
import Uniform2754HighSourceOrderedEventOrdCoreShared

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset ForestMass RunChain PinFlow PinFlow.Route
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

def sharedTerm (U : Finset Pin) :=
  shared R e 46 U * completion R B (rawSolo R e) U

def sharedLayer (k : ℕ) := layerMass (rectangle R) (sharedTerm h path) k

def sharedTwoStep (σ : ℝ) : Prop :=
  TwoStep (rectangle R) (sharedTerm h path) σ

def sharedAddTwo (σ : ℝ) : Prop :=
  AddTwoPins (rectangle R) (sharedTerm h path) σ

/-- The budget leaves room for a geometric series starting at each
of the first two nonempty layers. -/
structure LayerBudget (σ : ℝ) : Prop where
  nonneg : 0 ≤ σ
  contract : σ < 1
  step : sharedTwoStep h path σ
  start : sharedLayer h path 2 + sharedLayer h path 3 ≤ (1-σ) * (1987/10000)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
