import Uniform2754TransportBottomDriver
import Uniform2754CallsGate
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place Channel)
open Search ShrincsGolfCandidate.Match
open Alias29.Shortage (Node Ans merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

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
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
