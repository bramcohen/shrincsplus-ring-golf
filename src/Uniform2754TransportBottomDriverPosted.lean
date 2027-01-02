import Uniform2754TransportBottomDriverAction
import Uniform2754TransportBottomDriverCovered
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
section
section
variable (m : Width) (pos : Place) (sk : Answer)
    (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))

abbrev Script := Data → Cursor (Owner m) (Book m) → (Owner m × Coord → Finset Label) →
  List (Probe.Query (Owner m × Coord))

variable (script : Script m) (offset : ℚ)
    (b : Base) (U : Table) (e : Data) (out : Cursor (Owner m) (Book m))

def finish (g : (physicalLayout m pos).Complete b U (control m pos e)
    (empty m) fuel out (pick m pos e)) :=
  let w := physicalLayout m pos
  let d := control m pos e
  let p := w.build (w.menus b U d g) (w.summary b U d g again fs)
  Probe.tally (script e out p.excluded) offset (original p)

def scoreAt :=
  if h : ∃ y, (physicalLayout m pos).Complete b U (control m pos e)
      (empty m) fuel y (pick m pos e) then
    finish m pos fuel again fs script offset b U e h.choose h.choose_spec
  else 0

theorem score_eq (g : (physicalLayout m pos).Complete b U (control m pos e)
    (empty m) fuel out (pick m pos e)) :
    scoreAt m pos fuel again fs script offset b U e =
      finish m pos fuel again fs script offset b U e out g := by
  have h : ∃ y, (physicalLayout m pos).Complete b U (control m pos e)
      (empty m) fuel y (pick m pos e) := ⟨out,g⟩
  rw [scoreAt,dif_pos h]
  have eq := Option.some.inj (h.choose_spec.run.symm.trans g.run)
  subst out
  rfl

def score :=
  scoreAt m pos fuel again fs script offset (base sk U) U (evidence policy U)

variable (T : Table) (h : Success m pos sk policy T fuel out)

set_option linter.constructorNameAsVariable false in
theorem score_part {x : Owner m × Coord → Label}
    (hx : x ∈ box ((physicalLayout m pos).build (menusAt m pos sk policy T fuel out h)
      (studyAt m pos sk policy T fuel out h again fs)).excluded)
    (mem : U ∈ (physicalLayout m pos).historyPart (base sk T) T
      (control m pos (evidence policy T)) h.run again fs x ∩ surroundings T) :
    let E := ((physicalLayout m pos).build (menusAt m pos sk policy T fuel out h)
      (studyAt m pos sk policy T fuel out h again fs)).excluded
    score m pos sk policy fuel again fs script offset U =
      Probe.tally (script (evidence policy T) out E) offset x := by
  intro E
  rw [mem_inter,surroundings_mem] at mem
  obtain ⟨hm,same⟩ := mem
  rw [score,base_eq sk U T same,known_evidence policy U T same]
  let w := physicalLayout m pos
  let b := base sk T
  let d := control m pos (evidence policy T)
  have rd := w.history_reads b T U d h.run again fs (x:=x)
  have hc := w.history_center b T U d h.run again fs (x:=x) hx
  rw [historyPart,part,mem_filter] at rd hc hm
  obtain ⟨g,_⟩ := hc hm
  have sel := w.history_selected b T U d h.run g again fs (rd hm)
  have exc := w.history_excluded b T U d h.run g again fs (x:=x)
  rw [historyPart,part,mem_filter] at exc
  rw [score_eq _ _ _ _ _ _ _ _ _ _ out g,finish]
  rw [sel,← exc hm]
  rfl

#print axioms score_part
end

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
