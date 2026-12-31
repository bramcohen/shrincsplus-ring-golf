import Alias29PinFlexDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000
structure Club {X : Type} (p : X → Path) (w : Path) (S : Finset X) (i j : ℕ) (M : ℚ) : Prop where
 first : i < 36
 width : j ≤ 8
 low : 0 ≤ M
 hit : ∀ v ∈ S, ∃ x, 0 ≤ x ∧ x ≤ size j/2 ∧
  (frame w i).atSite j ((p v).site (i+1+j)) (1024+x)
 one : ∀ U ⊆ S, (∀ v ∈ U, ∀ a ∈ U, (p v).site (i+1+j)=(p a).site (i+1+j)) →
  Sparse p blank U (i+1+j) M
variable {X : Type} {p : X → Path} {w : Path} {S T : Finset X} {i j t : ℕ} {M : ℚ}
def reused (i j : ℕ) (M : ℚ) := M*(2^j/(2:ℚ)^lag i)
variable (h : Club p w S i j M)
include h
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
