import Uniform2754OutsideTripleDepleteWholeProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
def Hits (w b : ℕ) (e : Token) : Prop :=
 lower e < (wholeStart b:ℤ)+w ∧ b < wholeJump e
instance (w b : ℕ) (e : Token) : Decidable (Hits w b e) := by unfold Hits; infer_instance
variable {k : Fin 3} {t n : ℕ} {a : Bucket n} {r : Ticket}
variable {W : Bucket n → ℚ}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
