import Uniform2754TransportBottomDriverBatch
import Uniform2754TransportBottomDriverRates
import Uniform2754TransportExterior
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

section
variable (m : Width) (pos : Place) (sk : Answer)
    (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    (f : Table → ℚ) (cap : ℚ)

def successes : Finset Table :=
  univ.filter (fun T => ∃ out, Success m pos sk policy T fuel out)

theorem global_bound (price : WalkRates m pos sk policy fuel again fs f cap) :
    (∑ U ∈ successes m pos sk policy fuel, f U) ≤
      cap * (successes m pos sk policy fuel).card :=
  exterior_bound (fun T => ∃ out, Success m pos sk policy T fuel out) f cap
    (fun T => positive_bound m pos sk policy T fuel again fs f cap
      (rates_of_walk m pos sk policy fuel again fs f cap price T))
end

variable (m : Width) (pos : Place) (sk : Answer)
    (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    (f : Table → ℚ) (cap : ℚ)

def Covered : Prop :=
  ∀ T, ∀ out, ∀ h : Success m pos sk policy T fuel out,
    let w := physicalLayout m pos
    let d := control m pos (evidence policy T)
    let a := menusAt m pos sk policy T fuel out h
    let u := studyAt m pos sk policy T fuel out h again fs
    let E := (w.build a u).excluded
    ∃ qs : List (Probe.Query (Owner m × Coord)), ∃ offset : ℚ,
      (∀ q ∈ qs, Probe.Blind E q) ∧ qs.length * Probe.ceiling + offset ≤ cap ∧
      ∀ x ∈ box E, ∀ U ∈ w.historyPart (base sk T) T d h.run again fs x ∩ surroundings T,
        f U ≤ Probe.tally qs offset x

theorem rates_of_cover (cover : Covered m pos sk policy fuel again fs f cap) :
    WalkRates m pos sk policy fuel again fs f cap := by
  intro T out h
  let a := menusAt m pos sk policy T fuel out h
  let u := studyAt m pos sk policy T fuel out h again fs
  let E := ((physicalLayout m pos).build a u).excluded
  have small (j) : (E j).card ≤ 24 := QueueSite.card a j
  obtain ⟨qs,offset,blind,budget,upper⟩ := cover T out h
  exact ⟨Probe.tally qs offset, upper, (Probe.batch E small qs offset blind).trans budget⟩

theorem covered_bound (cover : Covered m pos sk policy fuel again fs f cap) :
    (∑ U ∈ successes m pos sk policy fuel, f U) ≤
      cap * (successes m pos sk policy fuel).card :=
  global_bound m pos sk policy fuel again fs f cap
    (rates_of_cover m pos sk policy fuel again fs f cap cover)
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
