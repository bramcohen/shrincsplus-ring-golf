import Alias29ColumnKeyLaws
namespace Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open Alias29.SearchCost
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option exponentiation.threshold 10000
variable {D : Finset Query} {A : Type} [Fintype A] {l : Nat}
structure Layer (D : Finset Query) (A : Type) (l : Nat) where
 profile : A → Nat
 small : ∀ a, profile a < 7
 nt : ∀ a, profile a ≠ 3
 atLayer : ∀ a, layer (profile a) = l
 tape : ∀ a, Placement D (Block (profile a))
 checks : ∀ a, (D → Ans) → Check (profile a)
 stable : ∀ a b x v, checks b ((tape a).install x v) = checks b x
 held : ∀ a b x v, (tape b).pick ((tape a).install x v) = (tape b).pick x
 separate : ∀ a b, b ≠ a → ∀ x i j, (tape a).pick x i ≠ (tape b).pick x j
namespace Layer
variable (t : Layer D A l)
end Layer
end
end Alias29.Shortage.Keys
