import Uniform2754TransportBottomDriverAction
import Uniform2754TransportBottomDriverTests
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

def dummy (m : Width) : Owner m × Coord := (⟨0,by cases m <;> decide⟩,.inl (false,false,0))

abbrev Posted (n : ℕ) := Data → Cursor (Owner m) (Book m) → (Owner m × Coord → Finset Label) →
    Fin n → Action (Owner m × Coord)

variable {n : ℕ} (p : Posted m n)

def checks : Script m := fun e y E =>
  List.ofFn (fun i => Action.query (physicalLayout m pos) E (dummy m) (p e y E i))

theorem checks_bound :
    (∑ U ∈ successes m pos sk policy fuel,
      score m pos sk policy fuel again fs (checks m pos p) 0 U) ≤
      (n * Probe.ceiling) * (successes m pos sk policy fuel).card := by
  apply score_bound
  · intro e y E t ht
    rw [checks,List.mem_ofFn] at ht
    obtain ⟨i,rfl⟩ := ht
    exact Action.blind _ _ _ _
  · intro e y E
    rw [checks,List.length_ofFn,add_zero]

private theorem tally_nonneg {D : Type} (qs : List (Probe.Query D)) (x : D → Label) :
    0 ≤ Probe.tally qs 0 x := by
  unfold Probe.tally
  rw [add_zero]
  induction qs with
  | nil => simp
  | cons a qs ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (by unfold Probe.debit; split <;> decide) ih

private theorem tally_one {D : Type} {qs : List (Probe.Query D)} (x : D → Label)
    (q : Probe.Query D) (mem : q ∈ qs) (hit : Probe.hit q x) :
    1 ≤ Probe.tally qs 0 x := by
  induction qs with
  | nil => contradiction
  | cons a qs ih =>
    have he : Probe.tally (a::qs) 0 x = Probe.debit a x + Probe.tally qs 0 x :=
      by simp [Probe.tally]
    rw [he]
    rcases List.mem_cons.mp mem with rfl|h
    · rw [Probe.debit,if_pos hit]
      exact le_add_of_nonneg_right (tally_nonneg qs x)
    · exact (ih h).trans (le_add_of_nonneg_left (by unfold Probe.debit; split <;> decide))

def Incident (T : Table) : Prop :=
  ∃ out, ∃ h : Success m pos sk policy T fuel out,
    let w := physicalLayout m pos
    let a := menusAt m pos sk policy T fuel out h
    let u := studyAt m pos sk policy T fuel out h again fs
    let t := w.build a u
    ∃ i, Action.Clash w (p (evidence policy T) out t.excluded i) a u (original t)

theorem incident_one {T : Table} (bad : Incident m pos sk policy fuel again fs p T) :
    1 ≤ score m pos sk policy fuel again fs (checks m pos p) 0 T := by
  obtain ⟨out,h,i,clash⟩ := bad
  let w := physicalLayout m pos
  let a := menusAt m pos sk policy T fuel out h
  let u := studyAt m pos sk policy T fuel out h again fs
  let t := w.build a u
  let act := p (evidence policy T) out t.excluded i
  rw [score,score_eq _ _ _ _ _ _ _ _ _ _ out h.run,finish]
  apply tally_one (original t) (Action.query w t.excluded (dummy m) act)
  · rw [checks,List.mem_ofFn]
    exact ⟨i,rfl⟩
  · exact Action.clash_hit w (dummy m) act a u (original t) (admitted t) clash

private theorem count_le {I : Type} (s : Finset I) (P : I → Prop) [DecidablePred P]
    (f : I → ℚ) (one : ∀ i, P i → 1 ≤ f i) (pos : ∀ i ∈ s, 0 ≤ f i) :
    ((s.filter P).card : ℚ) ≤ ∑ i ∈ s, f i := by
  rw [← nsmul_one,← sum_const]
  refine le_trans (sum_le_sum (fun i hi => one i (mem_filter.mp hi).2)) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => pos i hi)

set_option linter.constructorNameAsVariable false in
theorem incident_bound :
    (((successes m pos sk policy fuel).filter
      (Incident m pos sk policy fuel again fs p)).card : ℚ) ≤
      (n * Probe.ceiling) * (successes m pos sk policy fuel).card := by
  refine le_trans ?_ (checks_bound m pos sk policy fuel again fs p)
  apply count_le
  · exact fun i => incident_one m pos sk policy fuel again fs p (T:=i)
  intro T ht
  rw [successes,mem_filter] at ht
  obtain ⟨out,h⟩ := ht.2
  rw [score,score_eq _ _ _ _ _ _ _ _ _ _ out h.run,finish]
  exact tally_nonneg _ _

#print axioms incident_bound
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
