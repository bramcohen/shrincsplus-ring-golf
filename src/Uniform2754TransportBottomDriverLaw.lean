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
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
