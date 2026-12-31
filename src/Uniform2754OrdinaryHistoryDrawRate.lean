import Uniform2754OrdinaryHistoryDrawFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
open Full2754.Positive (stripOffsets)
def allowed (far : Bool) (j n : ℕ) :=
 if far then stripOffsets j n else Full2754.offsets 512 j n
def depths (far : Bool) (n : ℕ) :=
 (Icc 1 8).filter fun j => (allowed far j n).Nonempty
def scoreRate (u : ℕ) (v : Status) (d : Fin 4) (far : Bool) (n : ℕ)
    (o : Option Wide.Ticket) (y : Bool) :=
 ∑ j ∈ depths far n,chain (28+d.val) j (allowed far j n)
   (startCost u 7 (28+d.val) j v) o y
def rootRate (u : ℕ) (v : Status) (d : Fin 4) (o : Option Wide.Ticket) (y : Bool) :=
 chain (28+d.val) 0 {0} (startCost u 7 (28+d.val) 0 v) o y
variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
 {u j n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
