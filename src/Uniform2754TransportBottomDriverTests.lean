import Uniform2754TransportBottomDriverLaw
import Uniform2754TransportPrice
import Uniform2754TransportExterior
import Uniform2754TransportBottomDriverBatch
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
noncomputable section
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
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
end
noncomputable section
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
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
end
noncomputable section
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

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
noncomputable section
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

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
noncomputable section
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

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
end
noncomputable section
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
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
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
