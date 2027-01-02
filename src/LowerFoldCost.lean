import LowerFold
import LeafFoldRun

/-! Exact costs of the selector and paired loads over one absorbing
chain and over all nine. The surrounding marks, header and HASH
instructions are separate. -/
namespace Alias29.U2752.LowerFold
open Signer.Scan.Attached (Layer)
open LeafMark.Fold (total)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def chainSteps (l : Layer) (i : Nat) := total (steps l i) 0 (rounds l)
def chainCycles (l : Layer) (i : Nat) := total (cycles l i) 0 (rounds l)

def price (l : Layer) (i : Nat) : Nat × Nat :=
  variant l
    (if i < 4 then (1802,2120) else if i < 6 then (2055,2367) else (2203,2512))
    (if i < 4 then (1518,1770) else if i = 4 then (1722,1968)
      else if i = 5 then (1716,1962) else if i = 6 then (1837,2080) else (1831,2074))

theorem exact_price (l : Layer) {i : Nat} (hi : i < 9) :
    chainSteps l i = (price l i).1 ∧ chainCycles l i = (price l i).2 := by
  have checked : ∀ j : Fin 9, chainSteps l j.val = (price l j.val).1 ∧
      chainCycles l j.val = (price l j.val).2 := by
    cases l <;> decide +kernel
  exact checked ⟨i,hi⟩

private theorem replace {f g : Nat → Nat} (eq : ∀ i, i < 9 → f i = g i)
    (j n : Nat) (h : j+n ≤ 9) : total f j n = total g j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [total,total,eq j (by omega),ih (j+1) (by omega)]

theorem totals (l : Layer) :
    total (chainSteps l) 0 9 = variant l 17927 15009 ∧
    total (chainCycles l) 0 9 = variant l 20750 17238 := by
  rw [replace (f := chainSteps l) (g := fun i => (price l i).1)
        (fun _ hi => (exact_price l hi).1) 0 9 le_rfl,
      replace (f := chainCycles l) (g := fun i => (price l i).2)
        (fun _ hi => (exact_price l hi).2) 0 9 le_rfl]
  cases l <;> decide +kernel

end Alias29.U2752.LowerFold
