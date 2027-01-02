import Uniform2754TransportBottomDriverBatch
import Uniform2754TransportBottomDriver
import Uniform2754CallsGate
import Uniform2754TransportPrice
import Uniform2754TransportExterior
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
section
open Uniform2754.Calls.Wire (Place Channel)
open Search ShrincsGolfCandidate.Match
open Alias29.Shortage (Node Ans merkleNodeOf rsd)
variable {m : Width} (f : Upper) (pos : Place) (req : Uniform2754.Calls.Request)

def offers (a : Book m) := (rootInputs f pos a (levels m)).entries.take 722181

def answer (p : MatchPair m) := response f pos .offer p

def test (a : Book m) :=
  Uniform2754.Calls.walk req.good req.anyOffer (answer f pos) (offers f pos a) 14

def winner (a : Book m) : Option (MatchPair m) :=
  let result := test f pos req a
  if result.2 then none else ((offers f pos a).take result.1).getLast?

def demand (a : Book m) : Option (Owner m) :=
  let xs := offers f pos a
  let result := test f pos req a
  if result.2 ∧ xs.length < 722181 ∧
      (xs.filter (fun p => req.anyOffer (answer f pos p))).length < 14 then
    (rootInputs f pos a (levels m)).need
  else none

def choose (a : Book m) : Selection m :=
  match winner f pos req a with
  | some p => path ((levels m).length-1) 0 p
  | none => fun _ => ((0,0),(0,0))

def empty (m : Width) : Book m := fun _ => []

def record (a : Book m) (k : Owner m) : Event → Option Label → Book m
  | .offer p, some v => Function.update a k (a k ++ [(p,coarse v)])
  | _, _ => a

def driver (m : Width) : Driver (Owner m) (Book m) :=
  ⟨demand f pos req,record⟩

theorem accepted {a : Book m} {p : MatchPair m}
    (h : winner f pos req a = some p) :
    req.good (answer f pos p) = true ∧ demand f pos req a = none ∧
    ∀ k, ∃ v, (choose f pos req a k,v) ∈ a k := by
  have hw := h
  simp only [winner] at hw
  split at hw
  · contradiction
  rename_i hs
  have miss : (test f pos req a).2 = false := Bool.eq_false_iff.mpr hs
  obtain ⟨q,hq,hg⟩ := Uniform2754.Calls.walk_hit req.good req.anyOffer
    (answer f pos) (offers f pos a) 14 miss
  have eq : q=p := Option.some.inj (hq.symm.trans hw)
  subst q
  refine ⟨hg,by simp [demand,miss],?_⟩
  intro k
  have hp : p ∈ (rootInputs f pos a (levels m)).entries :=
    List.mem_of_mem_take (List.mem_of_mem_take (List.mem_of_getLast? hw))
  simp only [choose,h]
  apply root_picks f pos a hp k
  · simp
  · simpa only [height,zero_add,one_mul] using k.isLt

variable (w : Layout (Owner m)) (b : Base) (T : Table)
def records (s : Cursor (Owner m) (Book m)) :=
  ∀ k p v, (p,v) ∈ s.state k → Event.offer p ∈ (s.queues k).history

theorem records_initial : records (Layout.initial (empty m)) := by
  simp [records,Layout.initial,empty]

theorem records_move (s : Cursor (Owner m) (Book m)) (ok : records s) (k : Owner m) (e : Event) :
    records (w.move b T (driver f pos req m) s k e) := by
  intro i p v hm
  by_cases eq : i = k
  · subst i
    cases e with
    | extend b c x =>
      simp only [move,Function.update_self,State.apply]
      exact List.mem_append_left _ (ok k p v hm)
    | consume b x =>
      simp only [move,Function.update_self,State.apply]
      exact List.mem_append_left _ (ok k p v hm)
    | offer y =>
      simp only [move,driver,record,returned,Function.update_self,List.mem_append,
        List.mem_singleton,Prod.mk.injEq] at hm
      rcases hm with old|⟨rfl,_⟩
      · simp [move,State.apply,ok k p v old]
      · simp [move,State.apply]
  · simp only [move,Function.update_of_ne eq]
    apply ok i p v
    cases e <;> simpa only [move,driver,record,returned,Function.update_of_ne eq] using hm

theorem records_run {n} {s out : Cursor (Owner m) (Book m)} (ok : records s)
    (run : w.drive b T (driver f pos req m) n s = some out) : records out := by
  induction n generalizing s with
  | zero => cases run; exact ok
  | succ n ih =>
    rw [drive] at run
    split at run
    · cases run; exact ok
    split at run
    · contradiction
    split at run
    · exact ih (records_move f pos req w b T s ok _ _) run
    · contradiction

theorem complete {n} {s : Cursor (Owner m) (Book m)}
    (run : w.drive b T (driver f pos req m) n (Layout.initial (empty m)) = some s)
    (won : (winner f pos req s.state).isSome) :
    w.Complete b T (driver f pos req m) (empty m) n s (choose f pos req) := by
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp won
  refine ⟨run,?_⟩
  intro k
  obtain ⟨v,hv⟩ := (accepted f pos req hp).2.2 k
  exact records_run f pos req w b T records_initial run k _ v hv

#print axioms complete
end

section
section
section
open Uniform2754.Calls.Wire (Place Channel widen)
open Search ShrincsGolfCandidate.Match Finset
open scoped Classical
variable (m : Width) (pos : Place)
def physicalLayout : Layout (Owner m) where
  pos _ := widen pos
  owner k := k.castLE (show m.owners ≤ 64 by cases m <;> decide)
  unique _ _ _ h := Fin.ext (congrArg (@Fin.val 64) h)

abbrev Data := Upper × Uniform2754.Calls.Request
def evidence (policy : EnvironmentData → Uniform2754.Calls.Request) (T : Table) : Data :=
  (upperAnswers T,policy (preassigned T))
def control (e : Data) := driver e.1 pos e.2 m
def pick (e : Data) : Book m → Selection m := choose e.1 pos e.2

theorem known_evidence (policy : EnvironmentData → Uniform2754.Calls.Request) :
    Known (evidence policy) :=
  fun T U h => Prod.ext (known_upper T U h) (known_use policy T U h)

variable (sk : Answer) (policy : EnvironmentData → Uniform2754.Calls.Request) (T : Table)
  (fuel : ℕ) (out : Cursor (Owner m) (Book m))

def Success : Prop :=
  (physicalLayout m pos).drive (base sk T) T (control m pos (evidence policy T)) fuel
    (Layout.initial (empty m)) = some out ∧
  (winner (upperAnswers T) pos (policy (preassigned T)) out.state).isSome

theorem Success.run (h : Success m pos sk policy T fuel out) :
    (physicalLayout m pos).Complete (base sk T) T (control m pos (evidence policy T))
      (empty m) fuel out (pick m pos (evidence policy T)) :=
  complete (upperAnswers T) pos (policy (preassigned T))
    (physicalLayout m pos) (base sk T) T h.1 h.2

variable (h : Success m pos sk policy T fuel out)
  (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))

def menusAt (h : Success m pos sk policy T fuel out) :=
  (physicalLayout m pos).menus (base sk T) T (control m pos (evidence policy T)) h.run
def studyAt (h : Success m pos sk policy T fuel out) (again : List (Owner m))
    (fs : List (Visit (physicalLayout m pos))) :=
  (physicalLayout m pos).summary (base sk T) T (control m pos (evidence policy T)) h.run again fs

private theorem refine_replay {a : Finset Table} {b c : Table → Prop}
    (orig : ∀ U ∈ a ∩ surroundings T, b U)
    (new : ∀ U, (∀ k, ¬LocalKey k → U k = T k) → b U → c U) :
    ∀ U ∈ a ∩ surroundings T, c U := by
  intro U hu
  have val := orig U hu
  rw [Finset.mem_inter] at hu
  rw [surroundings_mem T U] at hu
  exact new U hu.2 val

set_option linter.constructorNameAsVariable false in
theorem law {x : Owner m × Coord → Label}
    (hx : x ∈ box ((physicalLayout m pos).build (menusAt m pos sk policy T fuel out h)
      (studyAt m pos sk policy T fuel out h again fs)).excluded) :
    let w := physicalLayout m pos
    let d := control m pos (evidence policy T)
    let a := menusAt m pos sk policy T fuel out h
    let u := studyAt m pos sk policy T fuel out h again fs
    let piece := w.historyPart (base sk T) T d h.run again fs x ∩ surroundings T
    let whole := w.historyEvent (base sk T) T d h.run again fs ∩ surroundings T
    ((piece.card : ℚ) / whole.card =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j)) ∧
    ∀ U ∈ piece, Success m pos sk policy U fuel out ∧
      (∀ f ∈ fs, f.Stable T U (base sk T)) ∧
      w.transcript (base sk U) U (out:=out) again fs = w.transcript (base sk T) T (out:=out) again fs := by
  intro w d a u piece whole
  obtain ⟨eq,replay⟩ := w.bottom_law sk (evidence policy) (control m pos) (fun _ => empty m)
    (fun _ => fuel) (pick m pos) T h.run again fs (known_evidence policy) hx
  refine ⟨eq,refine_replay T replay ?_⟩
  intro U he r
  refine ⟨⟨r.1.run,?_⟩,r.2⟩
  rw [known_upper U T he,known_data U T he]
  exact h.2

#print axioms law
end

open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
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

open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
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

open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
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
