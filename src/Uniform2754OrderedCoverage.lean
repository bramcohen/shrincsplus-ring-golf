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
* `unprojected_load_le_53`: under `Coverage`, an unprojected cell at date `j + 1 <= 32` with `e + 1 < cutOf k` has
  `e + 1 <= 53`.  Together with `fineDest` (`e + 1 <= 73` for active `q`) this is the load side of the menu.

The size side (`SizeCoverage`) lives in `OrderedMenuOfCoverage`, stated over the actual `AtBy` destinations.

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

/-- The first inactive load of each class (`Alias29ContactsWaveCases.edgeCut`): `Active k q` is `28 < q < cutOf k`. -/
def cutOf (k : Fin 3) : ℕ := if k = 0 then 69 else if k = 1 then 73 else 74

/-- Every active class `k`, date `j` in `26..31`, load `n` in `54..cutOf k - 1` and size class `m` is projected
(w5 checked the 590 table keys: `k = 0` covers `n = 54..68`, `k = 1` `n = 54..72`, `k = 2` `n = 54..73`, sizes `3..11`). -/
def CoverageAt (k : Fin 3) : Prop :=
  ∀ j < 32, 26 ≤ j → ∀ n < cutOf k, 54 ≤ n → ∀ m : Fin 9, projB k n j m = true

instance (k : Fin 3) : Decidable (CoverageAt k) := by unfold CoverageAt; infer_instance

def Coverage : Prop := ∀ k : Fin 3, CoverageAt k

theorem unprojected_load_le_53 (hC : Coverage) {k : Fin 3} {e j : ℕ} {m : Fin 9}
    (hj : j < 32) (hj' : 26 ≤ j) (hc : e + 1 < cutOf k) (hu : ¬ proj k (e + 1) j m) : e + 1 ≤ 53 := by
  by_contra hn
  exact hu (projB_proj (hC k j hj hj' (e + 1) hc (by omega) m))

#print axioms projB_proj
#print axioms unprojected_load_le_53

end Uniform2754.PriceBridge
