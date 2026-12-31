import Alias29PinAllProduct
import Alias29ContactsQuote
import Alias29ContactsEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 8100
variable {H X : Type} [Fintype H] [DecidableEq H]
def home (e : Bool) : ℚ := if e then 1 else 0
def away (e : Bool) : ℚ := if e then 0 else 1/6
def side (x : Site) (e : Bool) := fill x (home e) (away e)
def jointPrice (e : H → Bool) := packedOne (fun j => home (e j)) (fun j => away (e j))
theorem jointMoment (x : Site) (e : H → Bool) :
    (∑ z : Sample H, (∏ j, draws (fun i => side x (e i)) j (z j))*fraction x z) =
      jointPrice e := by
  have k := firstFlat x (fun j => side x (e j)) (fun j => away (e j))
    (fun _ => fillFlat ..)
  rw [onePack] at k
  simp only [side,fillCenter,moment,Masks.average,pow_one] at k
  exact k
theorem priceWitness (s : Finset H) (f : H → X → Site × Column) (B : H → Finset X)
    (M : H → ℚ) (x : Site) (e : ↥s → Bool)
    (onS : ∀ j : ↥s, ∀ y, (((B j.val).filter (fun a => f j.val a=y)).card:ℚ) ≤
      M j.val*draws (fun i => side x (e i)) j y)
    (offS : ∀ j ∉ s, ((B j).card:ℚ) ≤ M j) :
    (∑ a ∈ Fintype.piFinset B, fraction x (observe s f a)) ≤
      (∏ j, M j) * jointPrice e := by
  rw [←jointMoment x]
  exact subsetMass s f B M (draws (fun i => side x (e i))) onS offS (fraction x) (fractionPos x)
#print axioms priceWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
-- probe orig032 1231
