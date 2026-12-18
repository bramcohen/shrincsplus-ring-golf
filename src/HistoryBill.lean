import Increment
import Midpoint
import Partial

namespace Short2755.Primary.Grid
open PathRepair Shared RepairPool Diagonal
set_option maxHeartbeats 5000000

structure Item (slot q : ℕ) where
  pair : Growth
  terminal : ℚ
  nonneg : 0 ≤ terminal
  slices : List Slice
  split : pair.extra.value = terminal + (slices.map Slice.mass).sum
  weights : slices.map Slice.weight = (shares slot q).2

variable {slot q : ℕ}
def fee (i : Item slot q) :=
  let x := i.pair.direct.value
  let b := (shares slot q).1
  b*price (x/b) + (price (x+i.terminal)-price x)/b + (i.slices.map Slice.bill).sum

def eligible (s n : ℕ) :=
  (s = 25 ∧ 10 ≤ n ∧ n ≤ 27) ∨ (s = 30 ∧ 15 ≤ n ∧ n ≤ 27)

theorem fullFee (ok : eligible slot q) (xs : List (Item slot q)) :
    diag (full (xs.map Item.pair)) ≤ (xs.map fee).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    have eq : i.pair.full.value =
        i.pair.direct.value + i.terminal + (i.slices.map Slice.mass).sum := by
      change i.pair.direct.value + i.pair.extra.value = _
      rw [i.split,add_assoc]
    have hh : price i.pair.full.value ≤ fee i := by
      rw [eq]
      exact Grid.perLoad ok i.slices i.weights i.nonneg (eq ▸ i.pair.full.pos)
    exact add_le_add hh ih

-- Direct light costs and partner charges are paid just once.
-- The two estimates for repair growth can be chosen separately per history.
theorem history (ok : eligible slot q) (xs : List (Item slot q))
    (z : ℚ) (hz : 0 ≤ z) :
    let ps := xs.map Item.pair
    let y := gross (full ps) - gross (old ps)
    price (gross (full ps) + z) ≤
      price (gross (old ps)) + min
        (y * clip (gross (old ps)+y/2)/(2*d .equal))
        ((xs.map fee).sum - diag (old ps) + min (newCross ps) (spare ps)/(4*d .equal)) + z := by
  intro ps y
  have hg (l : List Growth) : gross (old l) ≤ gross (full l) := by
    induction l with
    | nil => exact le_rfl
    | cons p l ih => exact add_le_add (le_add_of_nonneg_right p.extra.pos) ih
  have inc := compareMethods ps y (by unfold y; ring) (sub_nonneg.mpr (hg ps))
  apply (Flex.fullIncrement hz).trans
  apply add_le_add _ le_rfl
  exact inc.trans (add_le_add le_rfl (min_le_min le_rfl
    (add_le_add (sub_le_sub (fullFee ok xs) le_rfl) le_rfl)))
#print axioms history
end Short2755.Primary.Grid
