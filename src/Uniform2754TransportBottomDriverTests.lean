import Uniform2754TransportBottomDriverScore
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable (m : Width) (pos : Place) (sk : Answer)
    (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))

set_option linter.constructorNameAsVariable false in
theorem score_bound (script : Script m) (offset cap : ℚ)
    (blind : ∀ e out E, ∀ q ∈ script e out E, Probe.Blind E q)
    (cost : ∀ e out E, (script e out E).length * Probe.ceiling + offset ≤ cap) :
    (∑ U ∈ successes m pos sk policy fuel,
      score m pos sk policy fuel again fs script offset U) ≤
      cap * (successes m pos sk policy fuel).card := by
  apply covered_bound m pos sk policy fuel again fs
  intro T out h
  let E := ((physicalLayout m pos).build (menusAt m pos sk policy T fuel out h)
      (studyAt m pos sk policy T fuel out h again fs)).excluded
  refine ⟨script (evidence policy T) out E,offset,
    blind (evidence policy T) out E,cost (evidence policy T) out E,?_⟩
  intro x hx U hu
  have r := score_part m pos sk policy fuel again fs script offset U out T h (x:=x) hx
  rw [mem_inter,surroundings_mem] at r hu
  exact (r hu).le

abbrev Choice := Data → Cursor (Owner m) (Book m) → (Owner m × Coord → Finset Label) →
    (Owner m × Coord) × Label
def single (q : Choice m) : Script m := fun e y E => [fun _ => q e y E]
def pair (q r : Choice m) : Script m := fun e y E => [fun _ => q e y E,fun _ => r e y E]

theorem single_bound (q : Choice m) :
    (∑ U ∈ successes m pos sk policy fuel,
      score m pos sk policy fuel again fs (single m q) 0 U) ≤
      Menu.f * (successes m pos sk policy fuel).card := by
  apply score_bound
  · intro e y E t ht
    simp only [single,List.mem_singleton] at ht
    subst t
    exact fun _ _ _ _ _ _ => rfl
  · intro e y E
    simp only [single,List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,one_mul,add_zero]
    exact exact_limits.2.2.1

theorem pair_bound (q r : Choice m) :
    (∑ U ∈ successes m pos sk policy fuel,
      score m pos sk policy fuel again fs (pair m q r) 0 U) ≤
      Menu.c * (successes m pos sk policy fuel).card := by
  apply score_bound
  · intro e y E t ht
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> exact fun _ _ _ _ _ _ => rfl
  · intro e y E
    rw [show (pair m q r e y E).length = 2 by rfl,Nat.cast_ofNat,add_zero]
    exact exact_limits.2.2.2.2

theorem fresh_bound (q : Choice m) :
    (∑ U ∈ successes m pos sk policy fuel,
      score m pos sk policy fuel again fs (single m q) Menu.m U) ≤
      Menu.c * (successes m pos sk policy fuel).card := by
  apply score_bound
  · intro e y E t ht
    simp only [single,List.mem_singleton] at ht
    subst t
    exact fun _ _ _ _ _ _ => rfl
  · intro e y E
    simp only [single,List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,one_mul]
    exact exact_limits.2.2.2.1

#print axioms fresh_bound
#print axioms single_bound
#print axioms pair_bound
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
