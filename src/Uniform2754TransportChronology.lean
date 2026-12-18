import Uniform2754TransportDriver
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option exponentiation.threshold 550
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K)
  (base : Base) (T : Table) (d : Driver K A)

omit [Fintype K] in
private theorem append_one {B : Type} (ks : List K) (nd : ks.Nodup) (k : K)
    (f g : K → List B) (l : List B)
    (hk : k ∈ ks) (same : ∀ j, j ≠ k → g j = f j) (last : g k = f k ++ l) :
    (ks.flatMap f ++ l).Perm (ks.flatMap g) := by
  induction ks with
  | nil => simp at hk
  | cons j js ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    by_cases h : j = k
    · subst j
      have e : js.flatMap g = js.flatMap f := by
        simp only [List.flatMap_def]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro i hi
        exact same i (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hi))
      rw [e,last,List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · rw [same j h]
      exact List.Perm.append_left _ (ih (List.nodup_cons.mp nd).2
        ((List.mem_cons.mp hk).resolve_left (Ne.symm h)))

def chronology (c : Cursor K A) := c.order.flatMap fun r => w.expand r.1 r.2
def sorted (c : Cursor K A) := (univ : Finset K).toList.flatMap fun k => w.issued k (c.queues k)

theorem advance_order {c : Cursor K A} (before : (w.chronology c).Perm (w.sorted c))
    (k : K) (e : Event) :
    (w.chronology (w.move base T d c k e)).Perm (w.sorted (w.move base T d c k e)) := by
  have eq : w.chronology (w.move base T d c k e) = w.chronology c ++ w.expand k e := by
    simp [chronology,move]
  rw [eq]
  refine (before.append_right _).trans (append_one _ (nodup_toList _) k _ _ _ (by simp) ?_ ?_)
  · intro j hj
    simp [move,hj]
  · cases e <;> simp [issued,move,State.apply]

theorem order_run {n : ℕ} {c out : Cursor K A} (run : w.drive base T d n c = some out)
    (before : (w.chronology c).Perm (w.sorted c)) :
    (w.chronology out).Perm (w.sorted out) := by
  induction n generalizing c with
  | zero =>
    simp only [drive,Option.some.injEq] at run
    subst c; exact before
  | succ n ih =>
    rw [drive] at run
    split at run
    · cases run; exact before
    split at run
    · contradiction
    split at run
    · exact ih run (w.advance_order base T d before _ _)
    · contradiction

variable {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
  (g : w.Complete base T d z n out choose)

def timeline (g : w.Complete base T d z n out choose) :
    Schedule w (w.winners T base _ (w.projected_win base T d g)) where
  again := []
  loss := []
  reads := w.chronology out
  order := by
    have first : (w.chronology (initial z)).Perm (w.sorted (initial z)) := by
      simp [chronology,sorted,initial,issued,start]
    apply (w.order_run base T d g.run first).trans
    have eq : w.batch (w.winners T base _ (w.projected_win base T d g)) =
        (fun k => w.issued k (out.queues k)) := by
      funext k
      exact congrArg (w.issued k) (w.projected base T d g k)
    simp only [script,List.append_nil,List.flatMap_nil,sorted,eq]
    exact .refl _

#print axioms timeline
end
end Uniform2754.Menu.Transport.QueueSite.Layout
