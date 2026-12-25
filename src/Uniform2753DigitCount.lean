import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators

/-!
Count bounded digit strings by sum and by the number of digits at their local maximum.
At radix 2^128 a monomial is just a natural number. The coefficient extraction below
requires only a bound on the number of words, independent of the degree.
-/

namespace Uniform2753.CountScreen
open Finset

abbrev Digits (n : ℕ) := Fin n → ℕ
def radix : ℕ := 2^128
def coeff (v k : ℕ) := v / radix^k % radix

/-- Terms below k fit below radix^k, and higher terms vanish after reduction. -/
theorem coeff_sum {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ) (small : s.card < radix) :
    coeff (∑ x ∈ s, radix ^ f x) k = (s.filter fun x => f x = k).card := by
  have pos : 0 < radix := by decide
  let lo := s.filter fun x => f x < k
  let ge := s.filter fun x => ¬ f x < k
  have lower : ∑ x ∈ lo, radix ^ f x < radix ^ k := by
    cases k with
    | zero => simp [lo]
    | succ j =>
      calc
        _ ≤ lo.card • radix ^ j :=
          sum_le_card_nsmul _ _ _ fun x hx =>
            Nat.pow_le_pow_right pos (Nat.le_of_lt_succ (mem_filter.mp hx).2)
        _ < radix ^ (j + 1) := by
          rw [smul_eq_mul, pow_succ']
          exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (card_filter_le _ _) small)
            (Nat.pow_pos pos)
  let eq := ge.filter fun x => f x = k
  let hi := ge.filter fun x => ¬ f x = k
  have eqs : eq = s.filter fun x => f x = k := by
    ext x
    simp only [eq, ge, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, not_lt.mpr h.2.ge⟩, h.2⟩⟩
  have middle : ∑ x ∈ eq, radix ^ f x = radix ^ k * eq.card := by
    rw [sum_congr rfl (g := fun _ => radix ^ k)
      (fun x hx => congrArg (radix ^ ·) (mem_filter.mp hx).2), sum_const, smul_eq_mul, mul_comm]
  have upper : radix ^ (k+1) ∣ ∑ x ∈ hi, radix ^ f x := by
    refine dvd_sum fun x hx => Nat.pow_dvd_pow _ ?_
    simp only [hi, ge, mem_filter] at hx
    omega
  obtain ⟨u, hu⟩ := upper
  have parts : ∑ x ∈ s, radix ^ f x =
      (∑ x ∈ lo, radix ^ f x) + radix ^ k * (eq.card + radix * u) := by
    rw [← sum_filter_add_sum_filter_not s (fun x => f x < k),
      ← sum_filter_add_sum_filter_not ge (fun x => f x = k), middle, hu,
      pow_succ, Nat.mul_add, Nat.mul_assoc]
  unfold coeff
  rw [parts, Nat.add_mul_div_left _ _ (Nat.pow_pos pos), Nat.div_eq_of_lt lower,
    zero_add, Nat.add_mul_mod_self_left, eqs,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (card_filter_le _ _) small)]

variable {n a b : ℕ}

def box (w : Digits n) := Fintype.piFinset fun i => range (w i)

@[simp] theorem mem_box {w d : Digits n} : d ∈ box w ↔ ∀ i, d i < w i := by
  simp only [box, Fintype.mem_piFinset, mem_range]

def starts (w d : Digits n) := (univ.filter fun i => d i = w i - 1).card
def degree (gap : ℕ) (w d : Digits n) := (∑ i, d i) + gap * starts w d

def geom (w : ℕ) := (radix ^ w - 1) / (radix - 1)

/-- A stricter bound can exclude a top. It never changes which digit is the top. -/
def factor (gap top bound : ℕ) :=
  if top < bound then geom top + radix ^ (top + gap) else geom bound

theorem factor_eq (gap top bound : ℕ) (h : bound ≤ top + 1) :
    factor gap top bound =
      ∑ d ∈ range bound, radix ^ (d + if d = top then gap else 0) := by
  have below (m : ℕ) (hm : m ≤ top) :
      ∑ d ∈ range m, radix ^ (d + if d = top then gap else 0) = geom m := by
    rw [geom, ← Nat.geomSum_eq (show 2 ≤ radix by decide)]
    apply sum_congr rfl
    intro d hd
    rw [if_neg (ne_of_lt (lt_of_lt_of_le (mem_range.mp hd) hm)), add_zero]
  unfold factor
  split
  · have : bound = top + 1 := by omega
    rw [this, sum_range_succ, below top le_rfl, if_pos rfl]
  · exact (below bound (by omega)).symm

def packed (gap : ℕ) (w bound : Digits n) :=
  (List.ofFn (fun i => factor gap (w i - 1) (bound i))).prod

theorem packed_eq (gap : ℕ) (w bound : Digits n) (h : ∀ i, bound i ≤ w i) :
    packed gap w bound = ∑ d ∈ box bound, radix ^ degree gap w d := by
  unfold packed box
  rw [List.prod_ofFn]
  simp_rw [fun i => factor_eq gap (w i - 1) (bound i) (by have := h i; omega)]
  rw [prod_univ_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [prod_pow_eq_pow_sum, sum_add_distrib, degree, starts, card_filter, Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero]

/-- Each row gives the prefix lengths at which the last b chains visit one pair. -/
def Hits (a : ℕ) (t : Digits b) (d : Digits (a + b)) : Prop :=
  ∃ i, t i ≤ d (Fin.natAdd a i)

instance (a : ℕ) (t : Digits b) (d : Digits (a + b)) : Decidable (Hits a t d) := by
  unfold Hits
  infer_instance

def covered (u : Digits a) (v : Digits b) (rows : List (Digits b)) :=
  (box (Fin.append u v)).filter fun d => ∀ t ∈ rows, Hits a t d

/-- Inclusion-exclusion on the pairs, leaving the plain chains outside the recursion. -/
def foldPairs (gap : ℕ) (w : Digits b) : List (Digits b) → Digits b → ℕ
  | [], v => packed gap w v
  | t :: ts, v => foldPairs gap w ts v - foldPairs gap w ts (fun i => min (v i) (t i))

theorem packed_covered (gap : ℕ) (u : Digits a) (w v : Digits b) (rows : List (Digits b))
    (hv : ∀ i, v i ≤ w i) :
    packed gap u u * foldPairs gap w rows v =
      ∑ d ∈ covered u v rows, radix ^ degree gap (Fin.append u w) d := by
  induction rows generalizing v with
  | nil =>
    have sub : ∀ i, Fin.append u v i ≤ Fin.append u w i := by
      intro i
      cases i using Fin.addCases with
      | left j => simp
      | right j => simpa using hv j
    simp only [covered, List.not_mem_nil, false_implies, implies_true, filter_true, foldPairs]
    rw [← packed_eq _ _ _ sub]
    simp only [packed, List.prod_ofFn, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  | cons t ts ih =>
    have yes : covered u v (t :: ts) = (covered u v ts).filter (Hits a t) := by
      ext d
      simp [covered, and_left_comm, and_comm]
    have no : covered u (fun i => min (v i) (t i)) ts =
        (covered u v ts).filter (fun d => ¬ Hits a t d) := by
      ext d
      simp only [covered, mem_filter, mem_box]
      rw [show (¬ Hits a t d) ↔ ∀ j, d (Fin.natAdd a j) < t j by simp [Hits]]
      have e : (∀ i, d i < Fin.append u (fun j => min (v j) (t j)) i) ↔
          (∀ i, d i < Fin.append u v i) ∧ ∀ j, d (Fin.natAdd a j) < t j := by
        simp [Fin.forall_fin_add, forall_and, and_assoc]
      rw [e, and_right_comm]
    rw [foldPairs, Nat.mul_sub_left_distrib, ih v hv,
      ih _ (fun i => le_trans (min_le_left _ _) (hv i)), yes, no]
    exact Nat.sub_eq_of_eq_add (sum_filter_add_sum_filter_not _ _ _).symm

#print axioms coeff_sum
#print axioms packed_covered
end Uniform2753.CountScreen
