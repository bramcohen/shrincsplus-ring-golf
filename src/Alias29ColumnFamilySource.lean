import Alias29ColumnFamilyAddresses
import Alias29ColumnFamilyLayout
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000
variable {D : Finset Query} {A : Type} {l : Nat} {g : Layout A l}
def OpenSpace (D : Finset Query) := ∀ l ≤ 3, ∀ q, region l q → q ∈ D
def Agrees (l : Nat) (x y : D → Ans) :=
 ∀ d : D, ¬region l d.val → qLow d.val ≠ 2 → x d = y d
structure Source (D : Finset Query) {A : Type} {l : Nat} (g : Layout A l) where
 tips : A → (D → Ans) → Leaves
 tests : ∀ a : A, (D → Ans) → Check (g.profile a)
 keep : ∀ a x y, Agrees l x y → tips a x = tips a y
 hold : ∀ a x y, Agrees l x y → tests a x = tests a y
namespace Source
variable (s : Source D g) (cap : OpenSpace D)
end Source
end
end Alias29.Shortage.Keys.Family
