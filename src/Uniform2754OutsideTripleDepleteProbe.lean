import Uniform2754OutsideTripleRepairBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
def denseStart (b : ℕ) := b*12
def denseJump (e : Token) := (reach e+11)/12
def DenseHits (b : ℕ) (e : Token) : Prop :=
 lower e < (denseStart b:ℤ)+37 ∧ b < denseJump e
instance (b : ℕ) (e : Token) : Decidable (DenseHits b e) := by unfold DenseHits; infer_instance
variable {k : Fin 3} {t n : ℕ} {a : Bucket n} {r : Ticket}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
