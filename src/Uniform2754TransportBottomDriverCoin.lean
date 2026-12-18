import Uniform2754TransportBottomDriverChannelBound
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable (m : Width) (pos : Place) (sk : Answer)
    (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    (f : Table → ℚ) (cap : ℚ)

def CoinRates : Prop :=
  ∀ T, ∀ out, ∀ h : Success m pos sk policy T fuel out,
    (physicalLayout m pos).FiberPrice (menusAt m pos sk policy T fuel out h)
      (studyAt m pos sk policy T fuel out h again fs) (surroundings T) f cap

set_option linter.constructorNameAsVariable false in
theorem coin_positive (price : CoinRates m pos sk policy fuel again fs f cap) (T : Table) :
    (∑ U ∈ positive m pos sk policy T fuel, f U) ≤
      cap * (positive m pos sk policy T fuel).card := by
  rw [positive_eq]
  apply (physicalLayout m pos).price_channels (surroundings T) f cap (base sk T)
    (control m pos (evidence policy T)) (empty m) fuel (pick m pos (evidence policy T))
    again fs (won m pos (evidence policy T)) (around T)
  intro U hu
  rw [surroundings_mem] at hu
  rw [matching (T:=T) (U:=U) hu]
  rw [← base_eq sk U T hu,← known_evidence policy U T hu]
  intro out accepted g
  exact price U out ((success_iff m pos sk policy fuel U out).mpr ⟨accepted,g⟩)

theorem coin_global (price : CoinRates m pos sk policy fuel again fs f cap) :
    (∑ U ∈ successes m pos sk policy fuel, f U) ≤
      cap * (successes m pos sk policy fuel).card :=
  exterior_bound (fun T => ∃ out, Success m pos sk policy T fuel out) f cap
    (coin_positive m pos sk policy fuel again fs f cap price)

#print axioms coin_global
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
