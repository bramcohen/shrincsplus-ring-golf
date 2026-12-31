import Alias29ColumnJointKeys
import Alias29RootMiss
namespace Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Alt131 Alias29.SearchCost
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option exponentiation.threshold 10000
variable {D : Finset Query} {A : Type}
abbrev Block (i : Nat) := Address (tr i) ⊕ Inp Node (tr i)
structure Check (i : Nat) where
 t : Nat
 s : Finset Nat
 low : t < CT (layer i)
 range : ∀ n ∈ s, n < NX (layer i)
 size : s.card = NS (layer i)
end
end Alias29.Shortage.Keys
