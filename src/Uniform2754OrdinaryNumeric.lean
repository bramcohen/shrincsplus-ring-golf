import Uniform2754OrdinarySelected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
 {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}
open Discount (Selection)
abbrev Terminal (H : Type) := Option H → Finset H → (H → ℕ) → ℚ
def numerical (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (s : Selection) (B : Terminal H) :=
 let D := ∑ j,withheld d (r j)
 let U := openOwners r b
 priceTree s.first (B none) s.depth 254 U
  (Ordinary2754.Second.need q z (28+d.val+1) 512 - D) ∅ (fun _ => 0) +
  ∑ y ∈ U,priceTree s.first (B (some y)) s.depth 254 (U.erase y)
    (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-D) ∅ (fun _ => 0)
variable {X : Type}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
