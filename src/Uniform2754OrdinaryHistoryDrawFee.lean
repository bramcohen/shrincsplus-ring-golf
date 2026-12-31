import Uniform2754OrdinaryHistoryDrawOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
variable {X : Type} {p : X → Path} {w : Path} {U : Finset X}
 {i j : ℕ} {D : Finset ℤ} {M N : ℚ}
def fee (i j : ℕ) (D : Finset ℤ) (M : ℚ) (y : Bool) :=
 if y then if 0 ∈ D then reused i j M else Full2754.Positive.reused i j M
 else D.card*M
def chain (i j : ℕ) (D : Finset ℤ) (M : ℚ) : Option Wide.Ticket → Bool → ℚ
 | none => fee i j D M
 | some t => fee (32+t.d.val) t.j (options 8 t.j t.n) (fee i j D M true)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
