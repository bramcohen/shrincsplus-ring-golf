import Uniform2754HighEndpointWeightedMoments
import Uniform2754HighEndpointCellReview

/-! Projected cells need only the role payment and its census bound.
The weights and moment signs follow from the billing definitions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace Billing
open scoped Classical
set_option maxHeartbeats 3000000

abbrev Selector := Fin 3 → ℕ → ℕ → Fin 9 → Prop

def RoleCell (k : Fin 3) (e j : ℕ) (m : Fin 9) (M : ℕ → ℚ) : Prop :=
  ∃ (A : Ticket → Bucket (e+1) → Prop) (F : Ticket → ℕ → ℚ),
    (∀ b, Exposed k (j+1) (fun x => A x b)) ∧
    (∀ b x, completeClass j (min 11 (45-j)) (min_le_left ..) m k (e+1) b x → A x b) ∧
    (∀ x s, s ∈ sizes (e+1) (min 11 (45-j)) m →
      probability (bySize k x j (min 11 (45-j)) s (A x)) ≤
        ∑ c ∈ range 3, ∑ d ∈ range (e+1+1), roleG s c d * F x d / 1024^c) ∧
    (∀ d ≤ e+1, Load.unitCap k * avg (fun x => F x d) ≤ M d)

def CellInputs (proj : Selector) : Prop :=
  ∀ k e j m, Link.Cell k e j m → proj k (e+1) j m →
    0 ≤ Link.cellWeight k e j ∧ Link.cellWeight k e j ≤ target k (e+1) j ∧
    (∀ d ≤ e+1, 0 ≤ moments k (e+1) j d) ∧ RoleCell k e j m (moments k (e+1) j)

def RoleInputs (proj : Selector) : Prop :=
  ∀ k e j m, Link.Cell k e j m → proj k (e+1) j m → ∀ hj : j < 44,
    RoleCell k e j m (fun d => total (grid (e+1)) (census k (Nat.succ_pos e) hj) k (e+1) j d / 2)

theorem inputs_of_roles {proj : Selector} (roles : RoleInputs proj) : CellInputs proj := by
  intro k e j m hc hp
  have hj : j < 44 := by unfold Link.Cell at hc; omega
  refine ⟨cellWeight_nn ..,cellWeight_target ..,fun d _ => moment_nn k e j hj d,?_⟩
  rw [funext (moment_eq k e j hj)]
  exact roles k e j m hc hp hj

theorem projectedSound_of_inputs {proj : Selector} (hI : CellInputs proj) :
    Link.ProjectedSound proj target moments := by
  intro k e j m hc hp
  obtain ⟨hw0,hwT,Mnn,A,F,seen,needed,pay,upper⟩ := hI k e j m hc hp
  have hj : j < 46 := by unfold Link.Cell at hc; omega
  exact cell_le_review hj (min_le_left ..) m seen needed F _ Mnn pay upper _ _ hw0 hwT

theorem projectedSound_of_roles {proj : Selector} (roles : RoleInputs proj) :
    Link.ProjectedSound proj target moments :=
  projectedSound_of_inputs (inputs_of_roles roles)

#print axioms projectedSound_of_roles
end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
