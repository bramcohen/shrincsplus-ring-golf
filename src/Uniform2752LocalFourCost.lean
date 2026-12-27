import Uniform2752LocalFourFee
import Uniform2754OrdinaryHistoryProbePickGuide

/-! Statement and proofs; built by the lead before landing.

LocalFour section 1: the two row costs and their minimum. `netComputed1 choose` is
`netComputed choose` with the second bound `best1` in place of `best` on both boards (plain and
shifted root and score), with the same selection `choose k n d m g r b` and the same outer maximum
with zero. `localFour choose` is the pointwise minimum of the two, row by row. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

open Wide.History2754.Witness.Discount Ordinary2754.Second Full2754.Positive

open Pool (BatchData)
open Paired.History2754Arrival

open Pool.BatchData

def netPlain1 (u : ℕ) (d : Fin 4) (g : H → Status) (r : H → Choice) (b : H → Run) :
    Board H := fun _ t A B => best1 (D:=t.D) d (fun _ => none)
      (fun v => t.apply v (fun _ => 0)) A B u g r b

def netShift1 (u : ℕ) (d : Fin 4) (g : H → Status) (r : H → Choice) (b : H → Run) :
    Board H := fun _ t A B => best1 (D:=Unit ⊕ t.D) d (fun v => some ((Assignment.separate v).1 ()))
      (fun v => t.apply (Assignment.separate v).2 (fun _ => 0)) A B u g r b

def netComputed1 (choose : Guide) : Costs :=
  fun k n d m g r b => max 0 (figure (r:=r) (b:=b) d n (Ordinary2754.cap n) m
    (choose k n d m g r b) (netPlain1 (Event.width k) d g r b) (netShift1 (Event.width k) d g r b))

/-- The cost of a row is the smaller of the two bounds, taken on the entire row. -/
def localFour (choose : Guide) : Costs :=
  fun k n d m g r b => min (netComputed choose k n d m g r b) (netComputed1 choose k n d m g r b)

theorem netComputed1_nonneg (choose : Guide) (k : Fin 3) (n : ℕ) (d : Fin 4) (m : Paired.Mask) (g : Fin n → Status)
    (r : Fin n → Choice) (b : Fin n → Run) :
    0 ≤ netComputed1 choose k n d m g r b := le_max_left ..

theorem localFour_nonneg (choose : Guide) (k : Fin 3) (n : ℕ) (d : Fin 4) (m : Paired.Mask) (g : Fin n → Status)
    (r : Fin n → Choice) (b : Fin n → Run) :
    0 ≤ localFour choose k n d m g r b :=
  le_min (le_max_left ..) (netComputed1_nonneg choose k n d m g r b)

theorem localFour_le_left (choose : Guide) (k : Fin 3) (n : ℕ) (d : Fin 4) (m : Paired.Mask) (g : Fin n → Status)
    (r : Fin n → Choice) (b : Fin n → Run) :
    localFour choose k n d m g r b ≤ netComputed choose k n d m g r b := min_le_left ..

theorem localFour_le_right (choose : Guide) (k : Fin 3) (n : ℕ) (d : Fin 4) (m : Paired.Mask) (g : Fin n → Status)
    (r : Fin n → Choice) (b : Fin n → Run) :
    localFour choose k n d m g r b ≤ netComputed1 choose k n d m g r b := min_le_right ..

#print axioms localFour_nonneg
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
