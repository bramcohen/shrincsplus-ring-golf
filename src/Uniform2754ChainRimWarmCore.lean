import Alias29PinFlexOrdinary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Warm
open Finset Contacts Cover Batch Paths PhysicalRanks Paired Partial.Flex
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
def units : Status → ℕ
 | .pending => 1
 | .centered => 0
 | .released a i r m =>
   if 4*a+i+1+11 ≤ 36 then 1 else
   if a ≤ 7 ∧ ¬(r=4 ∧ m=true) then 4 else 8
def density (g : Status) := (units g:ℚ)/2048
def assigned (v : Status) (M : ℚ) := if v.live then M else M*density v
def basicWeight (v : Status) (M : ℚ) (b : Bool) := if b then assigned v M else M
variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {M : ℚ}
 {v : Status} {u : ℕ} {key : X → Fin u} {n : ℕ} {a : X}
