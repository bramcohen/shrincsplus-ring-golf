import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Single-arrival slot accounting for uniform2754_chain.cpp.
Fix a lane, the other entrants and the physical destination rule (including
nextW) before changing test profiles. A test changes only the slot weights. -/
namespace Uniform2754.ChainSlot
open Finset

abbrev Slots := Fin 4 → ℚ

def price (rate cost : Slots) : ℚ := ∑ j, rate j * cost j

theorem price_mono {rate bound cost : Slots} (h : ∀ j, rate j ≤ bound j)
    (hc : ∀ j, 0 ≤ cost j) : price rate cost ≤ price bound cost :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (hc j)

-- The cuts in uniform2754_chain_profiles.py, indexed from zero.
def p0 : Slots := ![1,1,1,1]
def p1 : Slots := ![2,1,1,1]
def p2 : Slots := ![0,2,1,1]
def p5 : Slots := ![0,0,4,0]
def p6 : Slots := ![0,0,0,4]

def recover (v1 v2 v5 v6 : ℚ) : Slots :=
  let c := v5 / 4
  let d := v6 / 4
  let b := (v2 - c - d) / 2
  let a := (v1 - b - c - d) / 2
  ![a,b,c,d]

/-- The triangular solve is exact even for signed linear combinations. -/
theorem reconstruct (cost : Slots) :
    recover (price p1 cost) (price p2 cost) (price p5 cost) (price p6 cost) = cost := by
  funext j
  fin_cases j <;>
    simp [price, Fin.sum_univ_four, p1, p2, p5, p6, recover, Matrix.cons_val_two,
      Matrix.cons_val_three] <;> ring

-- The Nat expression agrees definitionally with ChainHistory.spike.
def spike (t : Fin 4) : Slots := fun j =>
  ((if j.val < t.val then 0 else if j.val = t.val then 4
    else if j.val = t.val + 1 then 2 else 1 : ℕ) : ℚ)

def cap (c : Slots) : ℚ :=
  max (max (4*c 0 + 2*c 1 + c 2 + c 3) (4*c 1 + 2*c 2 + c 3))
      (max (4*c 2 + 2*c 3) (4*c 3))

theorem cap_eq (cost : Slots) :
    cap cost = max (max (price (spike 0) cost) (price (spike 1) cost))
                   (max (price (spike 2) cost) (price (spike 3) cost)) := by
  simp +decide [cap, price, Fin.sum_univ_four, spike]

/-- One common peak is chosen before the four slot costs are added. -/
theorem dominated {rate cost : Slots} (hc : ∀ j, 0 ≤ cost j)
    (h : ∃ t, ∀ j, rate j ≤ spike t j) : price rate cost ≤ cap cost := by
  obtain ⟨t, ht⟩ := h
  refine (price_mono ht hc).trans ?_
  rw [cap_eq]
  fin_cases t <;> simp

/-- Collect all continuations of the given slot, including any route weights. -/
def collect {R : Type*} (A : Finset R) (slot : R → Fin 4) (cost : R → ℚ) : Slots :=
  fun j => ∑ x ∈ A, if slot x = j then cost x else 0

theorem collect_price {R : Type*} (A : Finset R) (slot : R → Fin 4) (cost : R → ℚ)
    (rate : Slots) : price rate (collect A slot cost) = ∑ x ∈ A, rate (slot x) * cost x := by
  unfold price collect
  simp only [mul_sum]
  rw [sum_comm]
  simp [mul_ite]

/-- Per-lane bound from the four observed totals. No independence is required. -/
theorem single {R : Type*} (A : Finset R) (slot : R → Fin 4) (cost : R → ℚ)
    (hc : ∀ x ∈ A, 0 ≤ cost x) (rate : Slots) (h : ∃ t, ∀ j, rate j ≤ spike t j) :
    let bill := fun p : Slots => ∑ x ∈ A, p (slot x) * cost x
    bill rate ≤ cap (recover (bill p1) (bill p2) (bill p5) (bill p6)) := by
  dsimp only
  simp only [← collect_price, reconstruct]
  exact dominated (fun _ => sum_nonneg fun x hx => by split <;> [exact hc x hx; exact le_rfl]) h

/-- With one ordinary arrival, n candidates including w older ones, and
ordinary rate r in units of 1/4096, the solver multiplies the interpolated
bill by n*r. Division at n=0 is harmless since w must then vanish. -/
def mix (n w : ℕ) (r base boost : ℚ) : ℚ :=
  (n : ℚ) * r * (base + (w : ℚ) / n * (boost - base))

theorem mix_eq {n w : ℕ} (hw : w ≤ n) (r base boost : ℚ) :
    mix n w r base boost =
      ((n-w : ℕ) : ℚ) * r * base + (w : ℚ) * r * boost := by
  unfold mix
  rw [Nat.cast_sub hw]
  by_cases hn : n = 0
  · subst n
    simp [Nat.eq_zero_of_le_zero hw]
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

/-- The older profile doubles slot zero only. This identity exposes the
exact extra charge from applying the ordinary multiplier r to that profile. -/
theorem mix_excess {n w : ℕ} (hw : w ≤ n) (r base boost : ℚ) :
    mix n w r base boost =
      ((n-w : ℕ) : ℚ) * r * base + (w : ℚ) * boost +
        (w : ℚ) * (r - 1) * boost := by
  rw [mix_eq hw]
  ring

theorem boost_eq (cost : Slots) : price p1 cost = price p0 cost + cost 0 := by
  simp [price, Fin.sum_univ_four, p0, p1, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

theorem older {n w : ℕ} (hw : w ≤ n) {r : ℚ} (hr : 1 ≤ r)
    {cost : Slots} (hc : ∀ j, 0 ≤ cost j) :
    ((n-w : ℕ) : ℚ) * r * price p0 cost + (w : ℚ) * price p1 cost ≤
      mix n w r (price p0 cost) (price p1 cost) := by
  have h1 : ∀ j, 0 ≤ p1 j := by intro j; fin_cases j <;> norm_num [p1]
  have hb : 0 ≤ price p1 cost := sum_nonneg fun j _ => mul_nonneg (h1 j) (hc j)
  rw [mix_excess hw]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr)) hb)

#print axioms mix_eq
#print axioms older
#print axioms reconstruct
#print axioms single
end Uniform2754.ChainSlot
