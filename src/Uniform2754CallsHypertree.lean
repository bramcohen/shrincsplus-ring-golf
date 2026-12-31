import Uniform2754CallsCensus
import Alias29PortAll
import Alias29SearchMoment
import Alt131
import Alias29Cycles
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Uniform2754.Calls.Hypertree
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Node Ans tr)
open Alias29.SearchCost (layer Space gate
 search_fee rootFail root_fail)
open Alt131 (pL CT NX NS)
noncomputable section
open scoped Classical
set_option maxRecDepth 7500
set_option maxHeartbeats 1000000
structure Input (i : ℕ) where
 t : ℕ
 set : Finset ℕ
 carry : t < CT (layer i)
 range : ∀ n ∈ set, n < NX (layer i)
 size : set.card = NS (layer i)
abbrev Tape (i : ℕ) := Space (tr i)
namespace Input
variable {i : ℕ} (r : Input i)
end Input
end
end Uniform2754.Calls.Hypertree
namespace Uniform2754.Calls.Hypertree
open ShrincsGolfCandidate.Match Finset BigOperators
open Digest (Stage)
open Retry (Attempt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
abbrev Tail := Tape 1 × Tape 2
abbrev Path := Tape 0 × Tail
structure Program where
 first : Input 0
 second : Tape 0 → Input 1
 third : Tape 0 → Tape 1 → Input 2
namespace Program
variable (d : Program)
end Program
end
end Uniform2754.Calls.Hypertree
