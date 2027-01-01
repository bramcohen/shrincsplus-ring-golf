import Uniform2752LargeFirstReadHeadLists
import Uniform2752LargeFirstReadSievePurchase
import Uniform2752LargeFirstReadSieveSmall

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Reentry.LargePort.Donor
namespace Column

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

def initial (q : ℕ) (xs : List Arc) (r : ℕ) : ℚ :=
  let n := xs.length + (firstPlan q r).len xs
  (Small.fallNat r n : ℚ) / 2048^n * Family.premium xs.toFinset

theorem small_group (q : ℕ) (xs : List Arc) (r : ℕ) (w : Y → ℚ)
    (F : Finset (Fin ((firstPlan q r).len xs) → Y)) (V : Finset X)
    (edge : Fin V.card → Y → ℚ) (u : X → ℚ)
    (w0 : ∀ x, 0 ≤ w x) (e0 : ∀ i x, 0 ≤ edge i x)
    (freeCap : ∑ x, w x ≤ 3 * (gaps xs.toFinset).card)
    (namedCap : ∀ i, ∑ x, w x * edge i x ≤ (3 * 1024) * u (headOrder V i).val)
    (nn : 0 ≤ initial q xs r) :
    (∑ p ∈ F, initial q xs r * (∏ a, w (p a) / ((requiredCells q xs-8*a.val : ℕ) : ℚ)) *
      (∑ g : Fin V.card ↪ Fin ((firstPlan q r).len xs), ∏ j, edge j (p (g j)))) ≤
        purchase q xs r V.card * ∏ x ∈ V, u x := by
  rw [← heads_prod u V]
  exact small_weighted w edge w0 e0 F (gaps xs.toFinset).card
    (fun j => u (headOrder V j).val) freeCap namedCap _ nn _

#print axioms small_group
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
