import Uniform2754TransportAdaptive
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {K A : Type}

/-- A callback may request any owner after each step. Its private state may
contain previous decisions and values returned by other owners. -/
structure Driver (K A : Type) where
  next : A → Option K
  advance : A → K → Event → Option Label → A

structure Cursor (K A : Type) where
  state : A
  queues : K → State
  order : List (K × Event)

def initial (z : A) : Cursor K A := ⟨z,fun _ => start,[]⟩

variable (w : Layout K) (base : Base) (T : Table) (d : Driver K A)

def returned (k : K) : Event → Option Label
  | .offer v => some (w.delivered base T k v)
  | _ => none

variable [DecidableEq K]

def move (c : Cursor K A) (k : K) (e : Event) : Cursor K A :=
  ⟨d.advance c.state k e (w.returned base T k e),
   Function.update c.queues k ((c.queues k).apply e),c.order ++ [(k,e)]⟩

/-- A blocked or duplicate extension cannot be a successful completion. -/
def drive : ℕ → Cursor K A → Option (Cursor K A)
  | 0,c => some c
  | n+1,c =>
    match d.next c.state with
    | none => some c
    | some k =>
      match (c.queues k).next with
      | none => none
      | some e =>
        if (w.chains T base k).Clean ((c.queues k).apply e) then
          drive n (w.move base T d c k e)
        else none

theorem monotone {n : ℕ} {c out : Cursor K A} (h : w.drive base T d n c = some out)
    (k : K) : (c.queues k).history ⊆ (out.queues k).history := by
  induction n generalizing c with
  | zero =>
    simp only [drive,Option.some.injEq] at h
    subst c; exact List.Subset.refl _
  | succ n ih =>
    rw [drive] at h
    split at h
    · cases h; exact List.Subset.refl _
    · rename_i j _
      split at h
      · contradiction
      · rename_i e he
        split at h
        · refine List.Subset.trans ?_ (ih h)
          by_cases eq : k = j
          · subst k
            simp only [move,Function.update_self]
            cases e <;> exact fun _ hm => List.mem_append_left _ hm
          · simp [move,Function.update_of_ne eq]
        · contradiction

variable [Fintype K] (p : K → Policy) (h : w.Won T base p)
  (s : Schedule w (w.winners T base p h)) (fallback : Field → Half → Label)

theorem interleave {x : K × Coord → Label} {U : Table}
    (hx : x ∈ box (w.reference T base p h s fallback).t.excluded)
    (obs : w.observes (accepted (w.winners T base p h)) (w.study T base p h s fallback) x U)
    {n : ℕ} {c out : Cursor K A}
    (valid : ∀ k, (c.queues k).Valid)
    (finish : ∀ k, out.queues k = (w.trial T base p k).final)
    (run : w.drive base T d n c = some out) :
    w.drive base U d n c = some out := by
  induction n generalizing c with
  | zero => exact run
  | succ n ih =>
    rw [drive] at run ⊢
    cases next : d.next c.state with
    | none => simpa only [next] using run
    | some k =>
      cases step : (c.queues k).next with
      | none => simp [next,step] at run
      | some e =>
        simp only [next,step] at run
        split at run
        · have vs := (c.queues k).next_valid (valid k) step
          have sub := w.monotone base T d run k
          rw [finish k] at sub
          simp only [move,Function.update_self] at sub
          have ok := ((w.build (accepted (w.winners T base p h))
            (w.study T base p h s fallback)).clean x).mpr hx
          have good := (w.clean_both _ _ x U (w.observed_reads T base p h s fallback obs)
            ok k _ vs sub).2
          have same : w.returned base U k e = w.returned base T k e := by
            cases e with
            | extend | consume => rfl
            | offer v =>
              have hv : Event.offer v ∈ (w.trial T base p k).final.history :=
                sub (by simp [State.apply])
              exact congrArg some (w.same_offer base T p h s fallback hx obs k v
                ((((w.winners T base p h k).valid).offers v).mp hv))
          have m : w.move base U d c k e = w.move base T d c k e := by simp only [move,same]
          change (w.chains U base k).Clean ((c.queues k).apply e) at good
          simp only [step,if_pos good,m]
          apply ih _ run
          intro j
          by_cases eq : j = k
          · subst j; simpa only [move,Function.update_self] using vs
          · simpa only [move,Function.update_of_ne eq] using valid j
        · contradiction

#print axioms interleave
end
end Uniform2754.Menu.Transport.QueueSite.Layout
