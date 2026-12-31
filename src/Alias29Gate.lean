import Alias29PortAll
import Alias29SearchMoment
import Alt131
import Alias29Cycles
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Alias29.SearchCost
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Alt131
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
noncomputable section
def allowed (N C K t : ℕ) (s : Finset ℕ) (x : ℕ) : Bool :=
 decide (x < K*C*N ∧ x/N%C = t ∧ x%N ∈ s)
def gate (l t : ℕ) (s : Finset ℕ) (v : Ans) :=
 allowed (NX l) (CT l) KH t s (v.toNat % 2^144)
end
end Alias29.SearchCost
