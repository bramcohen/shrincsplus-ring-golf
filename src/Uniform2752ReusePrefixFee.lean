import Uniform2752ReuseLines

/-! 2,752 reuse draft: PrefixFee binomial counting (binom_ok, below_succ, below_add, tail_succ, below_ok,
excess_diff, sum_tail, gap_eq, first, triangular, total_eq, workload_le, overhead_ok) and the sheet cover.
`S` (Alias29.SearchCost.S in the original) is an explicit parameter; the four `thresholds` numerals of the
2,753 profile are NOT carried over as a theorem (see `ThresholdsFor`). -/
section
-- NewExcess
namespace Uniform2752.Reuse
open Finset BigOperators
set_option autoImplicit false
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000

def binom (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (binom n k * (n-k)) / (k+1)

theorem binom_ok (n k : ℕ) : binom n k = n.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def below (m n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => below m n k + binom n k * (m-1)^(n-k)

theorem below_succ (m n k : ℕ) :
    below m n (k+1) = below m n k + binom n k * (m-1)^(n-k) := by
  simp only [below]

theorem below_add (m n k : ℕ) :
    below m (n+1) (k+1) = (m-1)*below m n (k+1) + below m n k := by
  induction k with
  | zero => simp [below,binom,pow_succ,mul_comm]
  | succ k ih =>
    rw [below_succ m (n+1) (k+1),ih,binom_ok,Nat.choose_succ_succ',
      below_succ m n (k+1),binom_ok,below_succ m n k,binom_ok,Nat.add_sub_add_right]
    by_cases le : k+1 ≤ n
    · rw [show n-k=n-(k+1)+1 by omega,pow_succ]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1)];ring

theorem tail_succ (m n k : ℕ) :
    tail m (n+1) (k+1) = tail m n (k+1) + (tail m n k - tail m n (k+1)) / m := by
  simp only [tail]

variable {m : ℕ} (hm : 0 < m)
include hm

theorem below_ok (n k : ℕ) :
    (below m n k : ℝ) = (m:ℝ)^n * (1 - tail m n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [below,tail]
    | succ k =>
      have one : below m 0 (k+1) = 1 := by
        induction k with
        | zero => simp [below,binom]
        | succ k ih =>
          rw [below,ih,binom_ok,Nat.choose_eq_zero_of_lt (by omega : 0<k+1)]
          simp
      simp [one,tail]
  | succ n ih =>
    cases k with
    | zero => simp [below,tail]
    | succ k =>
      rw [below_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,ih,ih,tail,pow_succ]
      have hp : 0 < (m:ℝ) := by positivity
      field_simp
      <;> ring

theorem excess_diff (n k : ℕ) :
    excess m n k - excess m n (k+1) = tail m n (k+1) := by
  induction n with
  | zero => simp [excess,tail]
  | succ n ih =>
    rw [excess,excess,tail]
    rw [←ih]
    ring

theorem sum_tail (n k : ℕ) :
    ∑ i ∈ range n, tail m i (k+1) =
      (∑ i ∈ range n, tail m i k) - m * tail m n (k+1) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,tail_succ m n k]
    have hp : 0 < (m:ℝ) := by positivity
    field_simp
    <;> ring

def gap (m n : ℕ) : ℕ → ℤ
  | 0 => (n:ℤ)*m^n
  | k+1 => gap m n k - m*((m:ℤ)^n - below m n (k+1))

theorem gap_eq (n k : ℕ) :
    (gap m n k : ℝ) = (m:ℝ)^n * ∑ i ∈ range n, tail m i k := by
  induction k with
  | zero => simp [tail,gap]; ring
  | succ k ih =>
    rw [gap,Int.cast_sub,Int.cast_mul,Int.cast_sub,Int.cast_pow]
    push_cast
    rw [ih,below_ok hm,sum_tail hm]
    ring

def total (m C : ℕ) : ℕ → ℤ
  | 0 => (C:ℤ)*(C+1)*m^(C+1)
  | k+1 => total m C k - 2*m*gap m (C+1) (k+1)

theorem first (n : ℕ) : excess m n 0 = (n:ℝ)/m := by
  induction n with
  | zero => simp [excess]
  | succ n ih => rw [excess,ih,tail,Nat.cast_succ,add_div]

theorem triangular (C : ℕ) :
    2*(m:ℝ)*(∑ i ∈ range (C+1), excess m i 0) = C*((C:ℝ)+1) := by
  induction C with
  | zero => simp [excess]
  | succ C ih =>
    rw [sum_range_succ,mul_add,ih,first hm,Nat.cast_succ]
    have hp : 0 < (m:ℝ) := by positivity
    field_simp
    <;> ring

theorem total_eq (C k : ℕ) :
    (total m C k : ℝ) =
      2*m*(m:ℝ)^(C+1)*(∑ i ∈ range (C+1), excess m i k) := by
  induction k with
  | zero =>
    rw [total]
    push_cast
    rw [←triangular hm]
    ring
  | succ k ih =>
    have e : ∑ i ∈ range (C+1), excess m i (k+1) =
        (∑ i ∈ range (C+1), excess m i k) - ∑ i ∈ range (C+1), tail m i (k+1) := by
      rw [←sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      linarith only [excess_diff hm i k]
    rw [total,e,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    push_cast
    rw [ih,gap_eq hm]
    ring

theorem workload_le (C k : ℕ) :
    workload C m k ≤ 2*(∑ i ∈ range (C+1), excess m i k) := by
  have same (n : ℕ) : workload n m k + excess m n k =
      2*(∑ i ∈ range (n+1), excess m i k) := by
    induction n with
    | zero => simp [workload,excess]
    | succ n ih =>
      unfold workload at *
      rw [show n.succ+n.succ=n+n+1+1 by omega,sum_range_succ,sum_range_succ,
        show (n+n+1)/2=n by omega,show (n+n+1+1)/2=n+1 by omega,
        sum_range_succ (fun i => excess m i k)]
      linarith only [ih]
  rw [←same]
  have nn (n k : ℕ) : 0 ≤ tail m n k := by
    induction n generalizing k with
    | zero => cases k <;> simp [tail]
    | succ n ih =>
      cases k with
      | zero => simp [tail]
      | succ k =>
        rw [tail]
        have hp : 0 < (m:ℝ) := by positivity
        have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
        field_simp
        nlinarith [ih k,ih (k+1),mul_nonneg (ih (k+1)) (sub_nonneg.mpr mp)]
  refine le_add_of_nonneg_right ?_
  induction C with
  | zero => simp [excess]
  | succ C ih => rw [excess]; exact add_nonneg ih (div_nonneg (nn _ _) (by positivity))

def fits (S m C k overhead : ℕ) : Bool :=
  decide ((k:ℤ)*S*m*m^(C+1)+S*total m C k ≤
    ((overhead:ℤ)+S)*m*m^(C+1))

theorem overhead_ok {S : ℕ} (hS : 0 < S) {C k d : ℕ} (ok : fits S m C k d = true) {T : ℕ} (ht : 0 < T) :
    ((T-1+k:ℕ):ℝ) + workload C m k ≤ T + (d:ℝ)/S := by
  have eq : (k:ℝ)*S*m*m^(C+1)+S*(total m C k : ℝ) ≤
      ((d:ℝ)+S)*m*m^(C+1) := by
    unfold fits at ok
    have e := of_decide_eq_true ok
    exact_mod_cast e
  rw [total_eq hm] at eq
  have step : (k:ℝ) + 2*(∑ i ∈ range (C+1), excess m i k) ≤ 1 + (d:ℝ)/S := by
    have sp : (0:ℝ) < S := by exact_mod_cast hS
    apply (mul_le_mul_iff_of_pos_right (show (0:ℝ)<S*m*m^(C+1) by positivity)).mp
    rw [add_mul (1:ℝ),one_mul,show (d:ℝ)/S*(S*m*m^(C+1)) = d*m*(m:ℝ)^(C+1) by field_simp]
    linarith only [eq]
  rw [Nat.cast_add,Nat.cast_sub ht,Nat.cast_one]
  linarith only [step,workload_le hm C k]

end
end Uniform2752.Reuse

namespace Uniform2752.Reuse

/-- The 2,753 thresholds, kept as a statement only. The pairs (m,C) = (32,180),(56,263),(128,543),(256,1492)
are the same moduli/targets as `Uniform2752.Top.row` on main, but k, d and S must be re-derived for 2,752
(not decided here: no toolchain, and the d values are scaled by the original S = Alias29.SearchCost.S). -/
def ThresholdsFor (S : ℕ) (d0 d1 d2 d3 k0 k1 k2 k3 : ℕ) : Prop :=
  fits S 32 180 k0 d0 = true ∧ fits S 56 263 k1 d1 = true ∧
  fits S 128 543 k2 d2 = true ∧ fits S 256 1492 k3 d3 = true

#print axioms total_eq
#print axioms overhead_ok
end Uniform2752.Reuse
end
section
-- NewSheet
namespace Uniform2752.Reuse
set_option autoImplicit false
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

/-- Local copy of `Alias29.SearchCost.Mon` (that module is not on main). -/
def Mon (A : List ℕ) : Prop := ∀ i, i + 1 < A.length → A.getD i 0 ≤ A.getD (i + 1) 0

/-- Output cap of the original (`2^96`), named; not a 2,753 quantity. -/
def amountCap : ℕ := 2^96

structure PrefixRow where
  last : ℕ
  amount : ℕ
  ix : ℕ

def expand (p : ℕ) : List PrefixRow → List ℕ
  | [] => []
  | r::rs => List.replicate (r.last-p) r.amount ++ expand r.last rs

def pick (ls : List Line) (i : ℕ) := ls.getD i ⟨0,0,0⟩

def rowsOK (S : ℕ) (ls : List Line) (m d extra n p y : ℕ) : List PrefixRow → Bool
  | [] => p == n
  | r::rs => decide (p < r.last ∧ y ≤ r.amount ∧ extra ≤ r.amount ∧
        r.amount ≤ amountCap ∧ r.ix < ls.length) &&
      (pick ls r.ix).bill S m r.last d (r.amount-extra) &&
      rowsOK S ls m d extra n r.last r.amount rs

def Covers (P : ℕ → ℕ → Prop) (p y n : ℕ) (a : List ℕ) :=
  p + a.length = n ∧ ∀ i, i < a.length →
    (y::a).getD i 0 ≤ a.getD i 0 ∧ P (p+i+1) (a.getD i 0)

theorem extend {P : ℕ → ℕ → Prop} {p y n a q v : ℕ} {xs : List ℕ}
    (len : p+a = q) (mono : y ≤ v) (nonempty : 0 < a)
    (price : ∀ i, p < i → i ≤ q → P i v)
    (tail : Covers P q v n xs) :
    Covers P p y n (List.replicate a v ++ xs) := by
  have aux (b w u : ℕ) (l : u+b = q) (lo : p ≤ u)
      (h : w ≤ v) (e : b = 0 → w = v) :
      Covers P u w n (List.replicate b v ++ xs) := by
    induction b generalizing u w with
    | zero =>
      simp only [Nat.add_zero] at l
      subst u
      rw [e rfl,List.replicate_zero,List.nil_append]
      exact tail
    | succ b ih =>
      obtain ⟨l',s⟩ := ih v (u+1) (by omega) (by omega) le_rfl (fun _ => rfl)
      rw [List.replicate_succ,List.cons_append]
      refine ⟨by rw [List.length_cons]; omega,?_⟩
      rintro (_|i) hi
      · exact ⟨h,price _ (by omega) (by omega)⟩
      · rw [List.length_cons] at hi
        rw [show u+(i+1)+1 = u+1+i+1 by omega]
        exact s i (by omega)
  exact aux a y p len le_rfl mono (by omega)

def Charge (S : ℕ) (ls : List Line) (m d extra t y : ℕ) :=
  extra ≤ y ∧ y ≤ amountCap ∧ ∃ i < ls.length, (pick ls i).bill S m t d (y-extra) = true

theorem cover {S : ℕ} {ls : List Line} {m d extra n p y : ℕ} {rs : List PrefixRow}
    (ok : rowsOK S ls m d extra n p y rs = true) :
    Covers (Charge S ls m d extra) p y n (expand p rs) := by
  induction rs generalizing p y with
  | nil => simp [rowsOK] at ok; simp [Covers,expand,ok]
  | cons r rs ih =>
    rw [rowsOK,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨lt,le,hx,hy,idx⟩,bill⟩,rest⟩ := ok
    rw [expand]
    refine extend (by omega) le (by omega) ?_ (ih rest)
    intro i _ hi
    refine ⟨hx,hy,r.ix,idx,Nat.ble_eq_true_of_le ?_⟩
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)) _) (Nat.le_of_ble_eq_true bill)

theorem sheet {S : ℕ} {ls : List Line} {m d extra n : ℕ} {rs : List PrefixRow}
    (ok : rowsOK S ls m d extra n 0 S rs = true) :
    Mon (S :: expand 0 rs) ∧ ∀ j, 0 < j → j ≤ n →
      Charge S ls m d extra j ((S :: expand 0 rs).getD j 0) := by
  obtain ⟨len,h⟩ := cover ok
  constructor
  · intro i hi
    rw [List.length_cons] at hi
    exact (h i (by omega)).1
  · rintro (_|i) ht hi
    · omega
    · simpa only [Nat.zero_add, List.getD_cons_succ] using (h i (by omega)).2

#print axioms sheet
end
end Uniform2752.Reuse
end

