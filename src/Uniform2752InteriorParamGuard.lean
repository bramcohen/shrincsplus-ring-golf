import Uniform2752InteriorParamStrict
import Uniform2752InteriorParamRows
import Alias29ContactsPhysical

/-! Fixed-offset weights on the 1020 physical columns. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Contacts.GuardMask PhysicalRanks Bands InteriorFoldRecur
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def distance6 (i : Fin 6) : Fin 2049 :=
  match i.val with
  | 0 => 512
  | 1 => 513
  | 2 => 1024
  | 3 => 1025
  | 4 => 1536
  | _ => 1537

def centerMask (t x : Column) := mask (realize 0 x) (realize 0 t)

def outerMask (t : Column) (x : Fin 6 × Column) :=
  mask (realize (distance6 x.1) x.2) (realize 0 t)

abbrev Offsets := Σ h : Fin 5, Fin h.val → Fin 6

def orderedCount (c : ℕ) {h : ℕ} (o : Fin h → Fin 6) :=
  ∑ t : Column, ∑ v : Fin c → Column, ∑ w : Fin h → Column,
    score (outerMask t) (orTuple (centerMask t) v) (List.ofFn (fun i => (o i,w i)))

def strictTotal (c h : ℕ) :=
  ∑ t : Column, strictRow (cnt (orTuple (centerMask t) (n := c))) (cnt (outerMask t)) h

theorem sumOrdered (c h : ℕ) :
    ∑ o : Fin h → Fin 6, orderedCount c o = strictTotal c h := by
  unfold orderedCount strictTotal
  rw [sum_comm]
  exact sum_congr rfl fun t _ => offset_count (centerMask t) (outerMask t)
    (fun _ => mask_lt _ _) (fun _ => mask_lt _ _) c h

def guardUnit (g : ℚ) (c h : ℕ) :=
  g^h / (1020^(1+c+h) * (h.factorial : ℚ) * 2048^h)

def guardRate (g : ℕ → ℚ) (flag c : ℕ) :=
  ∑ h : Fin 5, (strictTotal c h.val : ℚ) * guardUnit (g flag) c h.val

def guardCost (g : ℚ) (c : ℕ) (x : Offsets) :=
  (orderedCount c x.2 : ℚ) * guardUnit g c x.1.val * 2^200

theorem guard_sum_exact (g : ℕ → ℚ) (flag c : ℕ) :
    ∑ x : Offsets, guardCost (g flag) c x = guardRate g flag c * 2^200 := by
  unfold guardCost guardRate
  rw [Fintype.sum_sigma,sum_mul]
  refine sum_congr rfl fun h _ => ?_
  try dsimp only
  rw [← sum_mul,← sum_mul,← Nat.cast_sum,sumOrdered]

theorem guard_fit (g : ℕ → ℚ) (s : State) (ok : goodEnd s) :
    ∑ x : Offsets, guardCost (g s.2.1.val) s.2.2.1.val x ≤ terminal (guardRate g) s := by
  rw [guard_sum_exact,terminal,if_pos ok]

#print axioms sumOrdered
#print axioms guard_sum_exact
#print axioms guard_fit
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
