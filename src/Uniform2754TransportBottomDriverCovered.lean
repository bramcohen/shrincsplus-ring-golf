import Uniform2754TransportBottomDriverBatch
import Uniform2754TransportBottomDriverLaw
import Uniform2754TransportPrice
import Uniform2754TransportExterior
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
section
section
variable (m : Width) (pos : Place) (sk : Answer)
    (policy : EnvironmentData → Uniform2754.Calls.Request) (T : Table) (fuel : ℕ)

def won (e : Data) (out : Cursor (Owner m) (Book m)) : Prop :=
  (winner e.1 pos e.2 out.state).isSome

def positive : Finset Table :=
  (surroundings T).filter (fun U => ∃ out, Success m pos sk policy U fuel out)

theorem success_iff (U : Table) (out : Cursor (Owner m) (Book m)) :
    Success m pos sk policy U fuel out ↔
      won m pos (evidence policy U) out ∧
      (physicalLayout m pos).Complete (base sk U) U (control m pos (evidence policy U))
        (empty m) fuel out (pick m pos (evidence policy U)) :=
  ⟨fun h => ⟨h.2,h.run⟩,fun h => ⟨h.2.run,h.1⟩⟩

set_option linter.constructorNameAsVariable false in
theorem positive_eq :
    positive m pos sk policy T fuel =
    (physicalLayout m pos).successful (base sk T) (control m pos (evidence policy T))
      (empty m) fuel (pick m pos (evidence policy T)) (surroundings T)
      (won m pos (evidence policy T)) := by
  unfold positive successful
  apply Finset.filter_congr
  intro U hu
  rw [surroundings_mem] at hu
  apply exists_congr
  intro out
  rw [success_iff,base_eq sk U T hu,known_evidence policy U T hu]

variable (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    (f : Table → ℚ) (cap : ℚ)

def Rates : Prop :=
  (physicalLayout m pos).Priced (base sk T) (control m pos (evidence policy T))
    (empty m) fuel (pick m pos (evidence policy T)) again fs (surroundings T)
    (won m pos (evidence policy T)) f cap

theorem positive_bound (price : Rates m pos sk policy T fuel again fs f cap) :
    (∑ U ∈ positive m pos sk policy T fuel, f U) ≤
      cap * (positive m pos sk policy T fuel).card := by
  rw [positive_eq]
  exact (physicalLayout m pos).price_bound (base sk T) (control m pos (evidence policy T))
    (empty m) fuel (pick m pos (evidence policy T)) again fs (surroundings T)
    (won m pos (evidence policy T)) (around T) f cap price

#print axioms positive_bound
end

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
