import HeavyLogReplace2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Log
variable {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

variable (p : Fin n → X) (stamp : X → ℕ)
  (v : Fin n → Records (State n L) L X)

theorem order (ok : ∀ i, stamp (p i) = i.val)
    (prev : ∀ i, (v i).prev = recent p i) (advance : ∀ i, (v i).next = put i)
    {m : ℕ} (w : Fin m → Fin n) (s : State n L) (t : ℕ)
    (index : ∀ i, (w i).val = t + i.val) :
    chronological stamp (List.ofFn (fun i => v (w i))) s t := by
  induction m generalizing s t with
  | zero => simp [chronological]
  | succ m ih =>
    rw [List.ofFn_succ,chronological]
    have start : (w 0).val = t := by simpa using index 0
    constructor
    · intro l x h
      rw [prev] at h
      exact (earlier p (w 0) s l stamp ok x h).trans_eq start
    intro l
    have tail : ∀ i : Fin m, (w i.succ).val = t+1+i.val := by
      intro i
      rw [index,Fin.val_succ]
      omega
    refine ⟨ih (fun i => w i.succ) _ (t+1) tail,?_⟩
    intro a ha
    cases m with
    | zero => simp at ha
    | succ m =>
      rw [List.ofFn_succ] at ha
      have e : a = v (w (Fin.succ (0 : Fin (m+1)))) := by simpa [eq_comm] using ha
      subst a
      rw [advance,prev,prev]
      intro b x h old
      refine retained p (w 0) (w (Fin.succ (0 : Fin (m+1)))) s l stamp ok ?_ b x h ?_
      · simpa [start] using tail 0
      exact old.trans_eq start.symm

theorem prices (bound : ∀ i s l, (v i).cost s l ≤
    (v i).basic s l + ((v i).prev s l).elim 0 (v i).extra)
    {m : ℕ} (w : Fin m → Fin n) (s : State n L) :
    priced (List.ofFn (fun i => v (w i))) s := by
  induction m generalizing s with
  | zero => simp [priced]
  | succ m ih =>
    rw [List.ofFn_succ,priced]
    exact fun l => ⟨bound _ _ _,ih (fun i => w i.succ) _⟩
end Log

#print axioms Log.order
#print axioms Log.prices
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
