import Uniform2754ChainThreeShortPrefix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
The signed expansion in three_grid_restarts.matrix and three_grid_pairs.atoms.
Work at fixed input counts, output coefficient and boundary masks. A history
keeps the whole rank draw and the chosen subsets. A selected silent path is
present only with its compulsory selection. No independence between slots,
or between the rank tests of one helper, is required.

The first bit of a test requires direct failure. The second permits a selection.
Incoming slots need no new test of direct failure. At an outgoing slot the next
word supplies the selection. At an ordinary pair-capable slot use 1 - 2f + fZ.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.WordMatrix
open Finset ShortPrefix
open _root_.Uniform2754.ChainThree.Quotient
noncomputable section

inductive Mode where
  | unused | direct | pair | miss | incoming | outgoing

abbrev Test := Bool × Bool

def accepts (m : Mode) (failed selected : Bool) : Bool :=
  match m with
  | .unused => !selected
  | .direct => !failed && !selected
  | .pair => failed == selected
  | .miss | .outgoing => failed && !selected
  | .incoming => selected

def coefficient : Mode → Test → ℤ
  | .unused, (false,false) => 1
  | .direct, (false,false) => 1
  | .direct, (true,false) => -1
  | .pair, (false,false) => 1
  | .pair, (true,false) => -2
  | .pair, (true,true) => 1
  | .miss, (true,false) => 1
  | .outgoing, (true,false) => 1
  | .incoming, (false,false) => -1
  | .incoming, (false,true) => 1
  | _, _ => 0

def allows (t : Test) (failed selected : Bool) : Bool :=
  (!t.1 || failed) && (!selected || t.2)

theorem slot (m : Mode) (failed selected : Bool) :
    (∑ t : Test, if allows t failed selected then coefficient m t else 0) =
      if accepts m failed selected then (1:ℤ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases m <;> cases failed <;> cases selected <;> decide

/-- A deferred failure in the left word requires a selection in the right.
A direct pass or a local witness uses only the nondeferred alternative. -/
theorem boundary (failed here later : Bool) :
    ((accepts .pair failed here && accepts .unused false later) ||
     (accepts .outgoing failed here && accepts .incoming false later)) =
      (accepts .pair failed (here || later) && !(here && later)) := by
  cases failed <;> cases here <;> cases later <;> decide

variable {ι H : Type} [Fintype ι] [DecidableEq ι] [Fintype H]

structure Event (ι : Type) where
  failed : ι → Bool
  selected : ι → Bool
  mass : ℕ

abbrev kept (m : ι → Mode) (x : Event ι) :=
  ∀ i, accepts (m i) (x.failed i) (x.selected i) = true

abbrev admitted (t : ι → Test) (x : Event ι) :=
  ∀ i, allows (t i) (x.failed i) (x.selected i) = true

open scoped Classical

def sign (m : ι → Mode) (t : ι → Test) := ∏ i, coefficient (m i) (t i)

def atom (X : H → Event ι) (t : ι → Test) :=
  ∑ h, if admitted t (X h) then (X h).mass else 0

def signed (m : ι → Mode) (X : H → Event ι) : ℤ :=
  ∑ t, sign m t * (atom X t : ℤ)

def count (m : ι → Mode) (X : H → Event ι) : ℕ :=
  ∑ h, if kept m (X h) then (X h).mass else 0

theorem history (m : ι → Mode) (x : Event ι) :
    (∑ t, if admitted t x then sign m t else 0) =
      if kept m x then (1:ℤ) else 0 := by
  have e := Fintype.prod_sum (fun (i : ι) (t : Test) =>
    if allows t (x.failed i) (x.selected i) then coefficient (m i) t else (0:ℤ))
  simp only [slot, prod_ite_zero, mem_univ, forall_const, prod_const_one] at e
  simpa only [admitted, sign, kept] using e.symm

/-- All cancellation precedes conversion to a natural number. -/
theorem signed_eq (m : ι → Mode) (X : H → Event ι) :
    signed m X = (count m X : ℤ) := by
  unfold signed atom count
  simp only [Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  calc
    _ = (∑ t, if admitted t (X h) then sign m t else 0) * ((X h).mass : ℤ) := by
      rw [sum_mul]
      refine sum_congr rfl fun t _ => ?_
      by_cases a : admitted t (X h) <;> simp [a]
    _ = _ := by
      rw [history]
      by_cases a : kept m (X h) <;> simp [a]

theorem signed_nonneg (m : ι → Mode) (X : H → Event ι) : 0 ≤ signed m X := by
  rw [signed_eq]
  exact Int.natCast_nonneg _

theorem absent (m : ι → Mode) (X : H → Event ι)
    (none : ∀ h, kept m (X h) → (X h).mass = 0) : signed m X = 0 := by
  rw [signed_eq]
  have z : count m X = 0 := by
    refine sum_eq_zero fun h _ => ?_
    split
    · exact none h (by assumption)
    rfl
  rw [z, Nat.cast_zero]

def price (m : ι → Mode) (X : H → Event ι) (d : ℕ) : ℚ :=
  (count m X : ℚ) / d

def rounded (S : ℕ) (m : ι → Mode) (X : H → Event ι) (d : ℕ) : ℕ :=
  ceilDiv ((signed m X).toNat * S) d

theorem entry {S d : ℕ} (hS : 0 < S) (hd : 0 < d)
    (m : ι → Mode) (X : H → Event ι) :
    0 ≤ price m X d ∧ price m X d ≤ (rounded S m X d : ℚ) / S := by
  unfold price rounded
  rw [signed_eq, Int.toNat_natCast]
  refine ⟨by positivity, (le_div_iff₀ (by positivity : (0:ℚ) < S)).mpr ?_⟩
  rw [div_mul_eq_mul_div, ← Nat.cast_mul]
  exact div_le_ceilDiv hd

/-- The radix, path denominator and label count may vary by entry.
For the short prefix there is one additional carrier factor. -/
theorem matrixBounds {S : ℕ} (hS : 0 < S) (m : ι → Mode)
    (X : ℕ → ℕ → ℕ → H → Event ι) {radix den : ℕ}
    (hr : 0 < radix) (hd : 0 < den) :
    Bounds S
      (fun l a k => price m (X l a k) (radix * (radix * den)^(l+a+1)))
      (fun l a k => rounded S m (X l a k) (radix * (radix * den)^(l+a+1))) := by
  intro l a k
  exact entry hS (by positivity) _ _

/-- Slot factors of three_grid_pairs.atoms, expressed at the alias site. -/
def xSlot (d v : ℕ) := if v = d+3 then 1 else 2
def ySlot (d v : ℕ) := if d+2 ≤ v then 2 else 0

omit [Fintype ι] in
private theorem slotProduct (s : Finset ι) (f : ι → ℕ) (le : ∀ i, f i ≤ 2) :
    (∏ i ∈ s, f i) ≤ 2^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [prod_insert h, card_insert_of_notMem h, pow_succ, mul_comm]
    exact Nat.mul_le_mul ih (le i)

omit [Fintype ι] in
/-- For three or more scheduled arrivals use this on the positive histories,
before forgetting which individual arrivals came from X and Y. -/
theorem fallback (mass d : ℕ) (X Y : Finset ι) (site : ι → ℕ) :
    mass * ((∏ i ∈ X, xSlot d (site i)) * ∏ i ∈ Y, ySlot d (site i)) ≤
      mass * 2^(X.card + Y.card) := by
  rw [pow_add]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul
    (slotProduct X _ (fun i => by unfold xSlot; split <;> decide))
    (slotProduct Y _ (fun i => by unfold ySlot; split <;> decide))

#print axioms fallback
#print axioms slot
#print axioms boundary
#print axioms signed_eq
#print axioms signed_nonneg
#print axioms absent
#print axioms matrixBounds

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.WordMatrix
