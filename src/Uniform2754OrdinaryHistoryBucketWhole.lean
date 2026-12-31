import Uniform2754OrdinaryHistoryBucketRate
import Uniform2754OrdinaryComputed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
 {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
 {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}
variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
 {g : H → Status} {M A N : H → ℚ}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
 {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
 {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}
variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
 {g : H → Status} {M A N : H → ℚ}
open Discount (Selection)
def bucketQuote (q z u : ℕ) (d : Fin 4) (m : Paired.Mask) (g : H → Status)
    (r : H → Choice) (b : H → Run) (s : Selection) (T : ℕ → ℕ → ℚ)
    (cost : CostOfHit) (root : CostOfRoot) : Terminal H :=
 fun y A f =>
  let U := match y with
   | none => A
   | some j => insert j A
  let B := fun j => if y=some j then root u (g j) d else cost u (g j) d y.isSome (f j)
  let v := plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
  charge s.early s.fuel7 q z d m r b U
   (fun x => Draws.retain8 q z b x s.late s.fuel8 [0,1,2,3])
   (bucketRates U v u B) (names U v) T
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch Partial Partial.Flex Partial.Flex.Wide
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Discount (Selection)
open Repeated (numerical bucketQuote bucketScore bucketRoot)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
def bucketComputed (choose : Guide) : Costs :=
 fun k n d m g r b =>
  let s := choose k n d m g r b
  max 0 (numerical n (cap n) d r b s
   (bucketQuote n (cap n) (Event.width k) d m g r b s table8 bucketScore bucketRoot))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
