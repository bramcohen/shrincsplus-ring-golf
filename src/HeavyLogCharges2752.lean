import HeavyLogProcess2752
import HeavyOwnerLegs2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Log
variable {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

namespace Budget
variable {E : X → X → Prop} {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X}
  {D : Finset (Fin n → L)}
variable (a : Budget E b e R A D)

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.Target.Owners (charges)

variable {q : ℕ} {F : Finset (Fin n → Fin q)} (u : Budget E b e R A F)
  (f : Fin n → Fin q) (l : Fin q)

def amount (i : Fin n) := u.full i (pre i.val f) (f i)

def selected {m : ℕ} (w : Fin m → Fin n) :=
  ((List.ofFn w).filter (fun i => decide (l = f i))).map (u.amount f)

theorem tail (hf : f ∈ F) {m : ℕ} (w : Fin m → Fin n) (t : ℕ)
    (index : ∀ i, (w i).val = t+i.val) :
    charges (fun i => (u.process.v (w i)).contact) (pre t f) (fun i => f (w i)) l =
      u.selected f l w := by
  induction m generalizing t with
  | zero => simp [charges,selected]
  | succ m ih =>
    have first : (w 0).val = t := by simpa using index 0
    have step : (u.process.v (w 0)).contact.next (pre t f) (f (w 0)) = pre (t+1) f := by
      rw [← first]
      exact pre_step f (w 0)
    have cost : (u.process.v (w 0)).contact.cost (pre t f) (f (w 0)) = u.amount f (w 0) := by
      rw [← first]
      exact u.on_path f hf (w 0)
    have rest := ih (fun i => w i.succ) (t+1) (by
      intro i
      rw [index,Fin.val_succ]
      omega)
    simp only [charges,step,rest]
    by_cases e : l = f (w 0)
    · simp [e,cost,selected,List.ofFn_succ]
    simp [selected,List.ofFn_succ,e]

theorem charges_eq (hf : f ∈ F) :
    charges (fun i => (u.process.v i).contact) u.process.s f l = u.selected f l id := by
  have init : u.process.s = pre 0 f := by funext i; simp [process,pre]
  rw [init]
  exact u.tail f l hf id 0 (by simp)
end Budget

end Log

#print axioms Log.Budget.tail
#print axioms Log.Budget.charges_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
