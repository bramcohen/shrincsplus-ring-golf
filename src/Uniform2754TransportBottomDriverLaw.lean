import Uniform2754TransportBottomDriverRun
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place Channel widen)
open Search ShrincsGolfCandidate.Match Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 470000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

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
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
