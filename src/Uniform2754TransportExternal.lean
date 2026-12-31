import Uniform2754TransportSwap
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option exponentiation.threshold 550
def Earlier (k : Cell) : Prop := ∀ b i, quarterCell b i ≠ k
def External {A : Type} (f : Table → A) : Prop :=
 ∀ T U, (∀ k, Earlier k → T k = U k) → f T = f U
variable (f g : Table → Base) (hf : External f) (hg : External g)
include hf hg in
variable {K A : Type} [DecidableEq K] (w : Layout K)
include hf hg in
end
end Uniform2754.Menu.Transport.QueueSite.Layout
