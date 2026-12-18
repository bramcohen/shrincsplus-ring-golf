import Uniform2754TransportBottomDriverPrice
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

def WalkRates : Prop :=
  ∀ T, ∀ out, ∀ h : Success m pos sk policy T fuel out,
    let w := physicalLayout m pos
    let d := control m pos (evidence policy T)
    let a := menusAt m pos sk policy T fuel out h
    let u := studyAt m pos sk policy T fuel out h again fs
    let E := (w.build a u).excluded
    ∃ fee : (Owner m × Coord → Label) → ℚ,
      (∀ x ∈ box E, ∀ U ∈ w.historyPart (base sk T) T d h.run again fs x ∩ surroundings T,
        f U ≤ fee x) ∧
      (∑ x ∈ box E, (∏ j, mass (x j) / norm (E j)) * fee x) ≤ cap

set_option linter.constructorNameAsVariable false in
theorem matching {T U : Table} (hu : ∀ k, ¬LocalKey k → U k = T k) : surroundings T = surroundings U := by
  ext V
  rw [surroundings_mem,surroundings_mem]
  exact ⟨fun h k hk => (h k hk).trans (hu k hk).symm,fun h k hk => (h k hk).trans (hu k hk)⟩

set_option linter.constructorNameAsVariable false in
theorem rates_of_walk (price : WalkRates m pos sk policy fuel again fs f cap) (T : Table) :
    Rates m pos sk policy T fuel again fs f cap := by
  intro U hu
  rw [surroundings_mem] at hu
  rw [matching (T:=T) (U:=U) hu]
  rw [← base_eq sk U T hu,← known_evidence policy U T hu]
  intro out won g
  exact price U out ((success_iff m pos sk policy fuel U out).mpr ⟨won,g⟩)

#print axioms rates_of_walk
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
