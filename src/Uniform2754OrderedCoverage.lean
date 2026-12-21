import Uniform2754WorkerPriceBridge
/-!
UNTESTED (not built by the author).

Piece (26): the table-coverage statement behind the ordered menu for dates 27..32.

`fineDest` cells can carry loads up to 73, but the ordered menu only allows load <= 53 before date 33, so those
cells are on the menu only if the price table projects them.  This module states that as a decidable proposition
and proves what follows from it; the check itself is in `OrderedCoverageCheck` (so a failing evaluation cannot
block this module).

* `projB`: Boolean form of `proj`, with `projB_proj`;
* `Coverage`: every `k`, every date `j` in `26..31`, every load `n` in `54..73` and every size class `m` is projected;
* `unprojected_load_le_53`: under `Coverage`, an unprojected cell at date `j + 1 <= 32` with `e + 1 <= 73` has
  `e + 1 <= 53`.  Together with `fineDest` (`e + 1 <= 73` for active `q`) this is the load side of the menu.

Consumer: the `menu` hypothesis of `OrderedEndpointPriced.endpointPriced_of_ordered_price` for `j = 26..31`.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open PriceTable

def projB (k : Fin 3) (n j : ℕ) (m : Fin 9) : Bool :=
  match lookup k n j with
  | some r => decide (m.val + 3 ∈ r.sizes)
  | none => false

theorem projB_proj {k : Fin 3} {n j : ℕ} {m : Fin 9} (h : projB k n j m = true) : proj k n j m := by
  unfold projB at h
  cases hl : lookup k n j with
  | none => simp [hl] at h
  | some r =>
    simp only [hl, decide_eq_true_eq] at h
    exact ⟨r, hl, h⟩

def Coverage : Prop :=
  ∀ k : Fin 3, ∀ j < 32, 26 ≤ j → ∀ n < 74, 54 ≤ n → ∀ m : Fin 9, projB k n j m = true

instance : Decidable Coverage := by unfold Coverage; infer_instance

theorem unprojected_load_le_53 (hC : Coverage) {k : Fin 3} {e j : ℕ} {m : Fin 9}
    (hj : j < 32) (hj' : 26 ≤ j) (he : e + 1 ≤ 73) (hu : ¬ proj k (e + 1) j m) : e + 1 ≤ 53 := by
  by_contra hn
  exact hu (projB_proj (hC k j hj hj' (e + 1) (by omega) (by omega) m))

#print axioms projB_proj
#print axioms unprojected_load_le_53

end Uniform2754.PriceBridge
