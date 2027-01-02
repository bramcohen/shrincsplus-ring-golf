import Uniform2752InteriorParamSweep
import Uniform2752InteriorHistoryCertificate

/-! Seeded exits use the original site and tick budgets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Uniform2752InteriorBandRates
open Contacts.Sieve.Large.Direct.Frame
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem seededLimit {T Λ : Type} {k : Fin 3} {e : ℕ} (exiting : Fin 9 → Finset T)
    (label : T → Λ) (counts : Fin 9 → ℕ)
    (allExits : ∀ b, (exiting b).card ≤ counts b)
    (cap : Bands.adjusted k counts ≤ e) :
    Bands.adjusted k (fun b => ((exiting b).image label).card) ≤ e :=
  Bands.adjusted_le.mpr fun b =>
    card_image_le.trans ((allExits b).trans (Bands.adjusted_le.mp cap b))

theorem seededPrice (J : Inputs) (triple : Bool) (s : ℕ) (g : Bool) (d : ℕ) :
    max (value (basic J.u J.q s) - d) 0 +
      ((extra J s g : ℚ) + exitUnit triple (s-J.j)) = localBase J triple s g d :=
  (add_assoc _ _ _).symm

theorem seededMargin {cs : Fin 3 → ℕ → ℕ} (total : tickSum cs ≤ 2220768243) :
    (∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val+1 then
      (spillTicks k (i.val+1) : ℚ) + handoff * cs k (i.val+1) else 0) + 6023742 ≤
      4271 * 2^19 := by
  have bound := tick_total total
  linarith only [bound]

#print axioms seededLimit
#print axioms seededPrice
#print axioms seededMargin
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
