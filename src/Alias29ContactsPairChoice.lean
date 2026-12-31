import Alias29ContactsStage
import Alias29ContactsPairTariff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

/-- A zero-activity word has three possible treatments. Plain dark incurs
no debit. A mandatory silent inner fixes one outgoing direction. A mandatory
outer instead uses two separate silent choices. -/
inductive Choice where
  | plain (r : Run)
  | muted (i : ℕ) (outer bit : Bool)
deriving DecidableEq, Repr

namespace Choice

def run : Choice → Run
  | plain r => r
  | muted .. => .dark

/-- Counting surrogate only, never used to give a digit credit. -/
def shape : Choice → Run
  | plain r => r
  | muted i .. => .visit i

def radius : Choice → ℕ
  | plain r => if r.wide then 2 else 1
  | muted _ outer _ => if outer then 4 else 1

def Matches (a w : Path) (s : ℕ) (x : Choice) :=
  Models a w s x.run ∧
    match x with
    | plain _ => True
    | muted i outer bit => i < 4 ∧ 0 < s+i ∧
        a.site (s+i) = pairSite (w.site (s+i)) (w.dir (s+i-1)) outer ∧
        a.dir (s+i) = if outer then bit else w.dir (s+i)

def reserved (i : ℕ) (outer flip : Bool) : List Choice :=
  if outer then [muted i true false,muted i true true]
  else (innerRuns i flip).map (fun r => if r=.dark then muted i false false else plain r)

variable {a w : Path} {s i : ℕ} {o : Bool} {x : Choice}

theorem assign (hi : i < 4) (t : 0 < s+i)
    (g : a.site (s+i)=pairSite (w.site (s+i)) (w.dir (s+i-1)) o) :
    ∃ x ∈ reserved i o (w.dir (s+i-1) != w.dir (s+i)), Matches a w s x := by
  obtain ⟨r,u,m⟩ := pairRun hi g
  cases o
  · simp only [reserved,Bool.false_eq_true,if_false]
    refine ⟨_,List.mem_map.mpr ⟨r,u,rfl⟩,?_⟩
    split
    · rename_i j;subst r
      refine ⟨m,hi,t,g,?_⟩
      have e := m.2 i hi
      rw [slot,event,g,innerChoice] at e
      change _ = Event.silent at e
      simp only [Bool.false_eq_true,if_false]
      cases c : w.dir (s+i-1) <;> cases d : w.dir (s+i) <;> cases b : a.dir (s+i) <;>
        simp [b,c,d,innerEvent] at e ⊢
    · exact ⟨m,trivial⟩
  · simp [forcedRuns] at u;subst r
    exact ⟨muted i true (a.dir (s+i)),by cases a.dir (s+i) <;> simp [reserved],m,hi,t,g,rfl⟩

theorem valid (h : Matches a w s x) : x.shape.valid := by
  cases x
  · exact h.1.1
  · exact h.2.1

theorem outset (h : Matches a w s x) :
    (x.shape.atSlot 0).central=(x.run.atSlot 0).central := by
  cases x
  · rfl
  · simp only [shape,run,Run.atSlot]; split <;> rfl

theorem finish (h : Matches a w s x) :
    (x.shape.atSlot 3).live=(x.run.atSlot 3).live := by
  cases x
  · rfl
  · simp only [shape,run,Run.atSlot]; split <;> rfl

#print axioms assign
end Choice
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
-- probe orig032 1231
