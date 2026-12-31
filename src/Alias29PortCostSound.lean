import Alias29SearchCost
import Alt131
import Alias29Cycles
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Alias29PortAll
import Alias29PortNode
open Finset BigOperators
namespace Alias29.SearchCost
open ShrincsGolfCandidate.Match
open Shp Pair
section pts
variable (key : ℕ → ℕ → ℕ) (E : ℕ) (G P : ℕ → ℝ)
def Ky (s : ℕ) : ℕ := key ((s + 1) / 2) (s / 2)
variable {key E G P}
variable (hG : ∀ t < E, G t ≤ G (t + 1)) (hP : ∀ s t, s ≤ t → P t ≤ P s)
include hG in
include hG hP in
include hG hP in
variable {u : ℕ → ℕ} {gE : ℕ} (hu : ∀ s ≤ E, P s ≤ u (Ky key s) / W) (hE : G E * S ≤ gE)
 (hK' : ∀ s t, Ky key s < Ky key t → s ≤ t)
include hG hP hu hE hK' in
include hG hP hu hE hK' in
include hG hP hu hE hK' in
end pts
end Alias29.SearchCost
