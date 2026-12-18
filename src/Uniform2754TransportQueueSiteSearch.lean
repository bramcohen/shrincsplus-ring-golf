import Uniform2754TransportQueueSiteAnswers
import Uniform2754TransportRequested
namespace Uniform2754.Menu.Transport.QueueSite.Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

inductive Event where
  | extend (b c : Bool) (i : Quarter)
  | consume (b : Bool) (p : Half)
  | offer (p : Half × Half)

structure State where
  top : Queue Half Half
  low : Bool → Queue Quarter Quarter
  history : List Event

def start : State := ⟨.empty, fun _ => .empty, []⟩

variable {A : Type}
def push (q : Queue A A) (b : Bool) (i : A) := if b then q.pushR i else q.pushL i

theorem reach_push {q : Queue A A} (h : q.Reach) (e : q.pending = [])
    {b i} (hi : i ∉ side q b) : (push q b i).Reach := by
  cases b
  · exact .left h e hi
  · exact .right h e hi

theorem side_push (q : Queue A A) (b : Bool) (i : A) (c : Bool) :
    side (push q b i) c = if c=b then side q c ++ [i] else side q c := by
  cases b <;> cases c <;> rfl
theorem examined_push (q : Queue A A) (b : Bool) (i : A) :
    (push q b i).examined = q.examined := by cases b <;> rfl

namespace State
variable (s : State)
structure Valid : Prop where
  root : s.top.Reach
  child : ∀ b, (s.low b).Reach
  linked : ∀ b, side s.top b = (s.low b).examined
  ext : ∀ b c i, Event.extend b c i ∈ s.history ↔ i ∈ side (s.low b) c
  mid : ∀ b p, Event.consume b p ∈ s.history ↔ p ∈ (s.low b).examined
  offers : ∀ p, Event.offer p ∈ s.history ↔ p ∈ s.top.examined

theorem initial : start.Valid := by
  exact ⟨.nil,fun _ => .nil,fun b => by cases b <;> rfl,
    fun b c i => by simp [start,side,Queue.empty], fun _ _ => by simp [start,Queue.empty],
    fun _ => by simp [start,Queue.empty]⟩

def apply : Event → State
  | .extend b c i => ⟨s.top, Function.update s.low b (push (s.low b) c i),
      s.history ++ [.extend b c i]⟩
  | .consume b p => ⟨push s.top b p, Function.update s.low b (s.low b).pop,
      s.history ++ [.consume b p]⟩
  | .offer p => ⟨s.top.pop,s.low,s.history ++ [.offer p]⟩

theorem extend (v : s.Valid) (_e : s.top.pending = []) {b c i}
    (f : (s.low b).pending = []) (hi : i ∉ side (s.low b) c) :
    (s.apply (.extend b c i)).Valid := by
  refine ⟨v.root,?_,?_,?_,?_,?_⟩
  · intro z
    by_cases hz : z=b
    · subst z; simpa [apply] using reach_push (v.child b) f hi
    · simpa [apply,hz] using v.child z
  · intro z
    by_cases hz : z=b
    · subst z; simp [apply,examined_push,v.linked]
    · simp [apply,hz,v.linked]
  · intro z y j
    by_cases hz : z=b
    · subst z
      by_cases hy : y=c
      · subst y; simp [apply,side_push,v.ext]
      · simp [apply,hy,side_push,v.ext]
    · simp [apply,hz,v.ext]
  · intro z p
    by_cases hz : z=b
    · subst z; simp [apply,examined_push,v.mid]
    · simp [apply,hz,v.mid]
  · simp [apply,v.offers]

theorem consume (v : s.Valid) (e : s.top.pending = []) {b p ps}
    (f : (s.low b).pending = p :: ps) :
    (s.apply (.consume b p)).Valid := by
  have fresh : p ∉ side s.top b := by
    rw [v.linked]
    have dis := (List.nodup_append'.mp (v.child b).valid.once).2.2
    exact fun hp => dis hp (by simp [f])
  have pe : (s.low b).pop.examined = (s.low b).examined ++ [p] := by simp [Queue.pop,f]
  refine ⟨reach_push v.root e fresh,?_,?_,?_,?_,?_⟩
  · intro z
    by_cases hz : z=b
    · subst z
      simpa [apply] using Queue.Reach.next (v.child b) (by simp [f])
    · simpa [apply,hz] using v.child z
  · intro z
    by_cases hz : z=b
    · subst z; simp [apply,side_push,pe,v.linked]
    · simp [apply,side_push,hz,v.linked]
  · intro z c i
    by_cases hz : z=b
    · subst z; simp only [apply,List.mem_append,List.mem_singleton,Function.update_self,v.ext]
      cases c <;> simp [side,Queue.pop]
    · simp [apply,hz,v.ext]
  · intro z j
    by_cases hz : z=b
    · subst z; simp [apply,pe,v.mid]
    · simp [apply,hz,v.mid]
  · simp [apply,examined_push,v.offers]

theorem offer (v : s.Valid) {p ps} (e : s.top.pending = p :: ps) :
    (s.apply (.offer p)).Valid := by
  refine ⟨.next v.root (by simp [e]),v.child,?_,?_,?_,?_⟩
  · intro b
    cases b <;> exact v.linked _
  · simp [apply,v.ext]
  · simp [apply,v.mid]
  · simp [apply,v.offers,Queue.pop,e]
end State

/-- When both sides are equally long, extend the left first. -/
def turn (q : Queue A A) : Bool := decide (q.right.length < q.left.length)

namespace State
variable (s : State)
/-- Each step consumes exactly one pending pair or extends one quarter.
There is no fall-through on a blocked extension. -/
def next : Option Event :=
  match s.top.pending with
  | p :: _ => some (.offer p)
  | [] =>
    let b := turn s.top
    let q := s.low b
    match q.pending with
    | p :: _ => some (.consume b p)
    | [] =>
      let c := turn q
      let xs := side q c
      if h : xs.length < 5 then
        let i : Quarter := ⟨xs.length,h⟩
        if i ∈ xs then none else some (.extend b c i)
      else none

theorem next_valid (v : s.Valid) {r} (e : s.next = some r) : (s.apply r).Valid := by
  unfold next at e
  split at e
  · rename_i p ps hp
    cases e
    exact s.offer v hp
  · rename_i ht
    dsimp only at e
    split at e
    · rename_i p ps hp
      cases e
      exact s.consume v ht hp
    · rename_i hp
      split at e
      · try dsimp only at e
        split at e
        · contradiction
        · rename_i hi
          cases e
          exact s.extend v ht hp hi
      · contradiction
end State

structure Chains where
  q : Bool → Bool → Chain Quarter
  h : Bool → Chain Half

namespace Chains
variable (t : Chains)

structure Clean (s : State) : Prop where
  q : ∀ b c, (t.q b c).scan [] (side (s.low b) c) = true
  h : ∀ b, (t.h b).scan [] (s.low b).examined = true

/-- The callback is queried before the next extension, permitting external
offer/refusal stops and a stop immediately after any offered pair. -/
def walk (stop : State → Bool) : ℕ → State → State
  | 0, s => s
  | fuel+1, s =>
    if stop s then s else
    match s.next with
    | none => s
    | some r =>
      let s' := s.apply r
      if t.Clean s' then walk stop fuel s' else s'

theorem valid (stop : State → Bool) (fuel : ℕ) {s} (v : s.Valid) :
    (t.walk stop fuel s).Valid := by
  induction fuel generalizing s with
  | zero => exact v
  | succ n ih =>
    rw [walk]
    split
    · exact v
    split
    · exact v
    · rename_i r e
      have h := s.next_valid v e
      dsimp only
      split
      · exact ih h
      · exact h

def run (stop : State → Bool) (fuel : ℕ) := t.walk stop fuel start
theorem run_valid (stop : State → Bool) (fuel : ℕ) : (t.run stop fuel).Valid :=
  t.valid stop fuel State.initial

def accept (s : State) (v : s.Valid) (clean : t.Clean s) (p : Half × Half)
    (win : Event.offer p ∈ s.history) : Accepted where
  top := s.top
  low := s.low
  good := v.root
  valid := v.child
  linked := v.linked
  chosen := p
  win := (v.offers p).mp win
  quarters := t.q
  halves := t.h
  qc := clean.q
  hc := clean.h

end Chains
#print axioms State.next_valid
#print axioms Chains.run_valid
end
end Uniform2754.Menu.Transport.QueueSite.Search
