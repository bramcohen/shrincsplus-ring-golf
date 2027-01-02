import Uniform2754TransportInterleave
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
section
variable {K A : Type} [DecidableEq K] (w : Layout K) (base : Base) (T : Table) (d : Driver K A)

theorem project_run {n : ℕ} {c out : Cursor K A} (h : w.drive base T d n c = some out)
    (k : K) (clean : (w.chains T base k).Clean (c.queues k)) :
    (w.chains T base k).Clean (out.queues k) ∧
      ∃ m, (w.chains T base k).walk (fun _ => false) m (c.queues k) = out.queues k := by
  induction n generalizing c with
  | zero =>
    simp only [drive,Option.some.injEq] at h
    subst c
    exact ⟨clean,0,rfl⟩
  | succ n ih =>
    rw [drive] at h
    split at h
    · cases h
      exact ⟨clean,0,rfl⟩
    · rename_i i _
      split at h
      · contradiction
      · rename_i e step
        split at h
        · rename_i he
          by_cases eq : k = i
          · subst i
            obtain ⟨ok,m,hm⟩ := ih h (by simpa only [move,Function.update_self] using he)
            refine ⟨ok,m+1,?_⟩
            simp only [move,Function.update_self] at hm
            simp [Chains.walk,step,he,hm]
          · have q := ih h (by simpa only [move,Function.update_of_ne eq] using clean)
            simpa only [move,Function.update_of_ne eq] using q
        · contradiction

structure Complete (z : A) (n : ℕ) (out : Cursor K A) (choose : A → K → Half × Half) : Prop where
  run : w.drive base T d n (initial z) = some out
  select : ∀ k, Event.offer (choose out.state k) ∈ (out.queues k).history

variable {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
  (g : w.Complete base T d z n out choose)

theorem components (k : K) (g : w.Complete base T d z n out choose) :
    (w.chains T base k).Clean (out.queues k) ∧
      ∃ m, (w.chains T base k).run (fun _ => false) m = out.queues k := by
  apply w.project_run base T d g.run k
  constructor
  · intro b c; cases c <;> rfl
  · intro b; rfl

def policies (g : w.Complete base T d z n out choose) (k : K) : Policy where
  stop _ := false
  fuel := (w.components base T d k g).2.choose
  choose _ := choose out.state k

include g in
theorem projected (k : K) :
    (w.trial T base (w.policies base T d g) k).final = out.queues k :=
  (w.components base T d k g).2.choose_spec

include g in
theorem projected_win : w.Won T base (w.policies base T d g) := by
  constructor
  · intro k
    rw [w.projected base T d g]
    exact (w.components base T d k g).1
  · intro k
    rw [w.projected base T d g]
    exact g.select k

#print axioms projected_win
end

variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (base : Base) (T : Table)
    (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
    (g : w.Complete base T d z n out choose)
    (s : Schedule w (w.winners T base _ (w.projected_win base T d g)))
    (fallback : Field → Half → Label)

set_option linter.constructorNameAsVariable false in
theorem driver_law {x : K × Coord → Label}
    (hx : x ∈ box (w.reference T base _ (w.projected_win base T d g) s fallback).t.excluded) :
    let p := w.policies base T d g
    let h := w.projected_win base T d g
    let a := accepted (w.winners T base p h)
    let u := w.study T base p h s fallback
    (Slice.prob (w.part a u x) / Slice.prob (w.event a u) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j)) ∧
    (∀ U ∈ w.part a u x, w.Complete base U d z n out choose) := by
  intro p h a u
  refine ⟨w.observed_search_law T base p h s fallback hx,?_⟩
  intro U hu
  rw [part,Finset.mem_filter] at hu
  refine ⟨?_,g.select⟩
  exact w.interleave base T d p h s fallback hx hu.2 (fun _ => State.initial)
    (fun k => (w.projected base T d g k).symm) g.run

#print axioms driver_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
