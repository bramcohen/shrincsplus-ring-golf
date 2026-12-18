import Uniform2754TransportBottomDriverLaw
import Uniform2754TransportPrice
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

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
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
