import Uniform2754WorkerPriceBridge
import Uniform2754OrderedMenu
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

* `SizeCoverage`: the size side.  The ordered menu allows `m + 3 <= 10` before date 33 and `m + 3 <= 8` at date 33,
  so the oversize classes (`m = 8` at `j = 26..31`; `m = 6, 7, 8` at `j = 32`) must be projected for every load
  `29 <= n < 78` (`n < cutOf k` at `j <= 31`, the `fineDest` range); `unprojected_size_le` is the consequence.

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
def Coverage : Prop :=
  ∀ k : Fin 3, ∀ j < 32, 26 ≤ j → ∀ n < cutOf k, 54 ≤ n → ∀ m : Fin 9, projB k n j m = true

instance : Decidable Coverage := by unfold Coverage; infer_instance

theorem unprojected_load_le_53 (hC : Coverage) {k : Fin 3} {e j : ℕ} {m : Fin 9}
    (hj : j < 32) (hj' : 26 ≤ j) (hc : e + 1 < cutOf k) (hu : ¬ proj k (e + 1) j m) : e + 1 ≤ 53 := by
  by_contra hn
  exact hu (projB_proj (hC k j hj hj' (e + 1) hc (by omega) m))

def SizeCoverage : Prop :=
  ∀ k : Fin 3, ∀ n < 78, 29 ≤ n →
    (∀ j < 32, 26 ≤ j → n < cutOf k → projB k n j (8 : Fin 9) = true) ∧
    (∀ m : Fin 9, 6 ≤ m.val → projB k n 32 m = true)

instance : Decidable SizeCoverage := by unfold SizeCoverage; infer_instance

theorem unprojected_size_le (hS : SizeCoverage) {k : Fin 3} {e j : ℕ} {m : Fin 9}
    (hj : j < 33) (hj26 : 26 ≤ j) (hn : 29 ≤ e + 1) (hn' : e + 1 < 78)
    (hn'' : j < 32 → e + 1 < cutOf k) (hu : ¬ proj k (e + 1) j m) :
    m.val + 3 ≤ Uniform2754.OrderedMenu.maxSize (j + 1) := by
  obtain ⟨h1, h2⟩ := hS k (e + 1) hn' hn
  by_cases hj32 : j < 32
  · have e1 : Uniform2754.OrderedMenu.maxSize (j + 1) = 10 := by
      unfold Uniform2754.OrderedMenu.maxSize
      rw [if_pos (by omega)]
    by_contra hc
    rw [e1] at hc
    have hm : m = (8 : Fin 9) := by
      apply Fin.ext
      have := m.isLt
      show m.val = 8
      omega
    subst hm
    exact hu (projB_proj (h1 j hj32 hj26 (hn'' hj32)))
  · have hj' : j = 32 := by omega
    subst hj'
    have e2 : Uniform2754.OrderedMenu.maxSize (32 + 1) = 8 := by
      unfold Uniform2754.OrderedMenu.maxSize
      rw [if_neg (by omega), if_pos (by omega)]
    by_contra hc
    rw [e2] at hc
    exact hu (projB_proj (h2 m (by omega)))

#print axioms projB_proj
#print axioms unprojected_load_le_53
#print axioms unprojected_size_le

end Uniform2754.PriceBridge
