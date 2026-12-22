import Uniform2754OrderedGapDirected
import Uniform2754OrderedGapSlice

-- Uniform2754OrderedGapExpTable
namespace Uniform2754.Small.Packed.Columns.Directed
open Finset
noncomputable section
set_option maxHeartbeats 2200000

/-- All weights sharing a growth rate can reuse one table. Each row
certificate is an integer inequality after clearing the rate denominator. -/
structure ExpTable (a b : ℕ) (T : ℕ → ℕ) (N : ℕ) : Prop where
  pos : 0 < b
  start : 2^124 ≤ T 0
  step : ∀ r < N, T r * a ≤ T (r+1) * (b * (r+1))

theorem ExpTable.bound {a b N : ℕ} {T : ℕ → ℕ} (h : ExpTable a b T N)
    {x : ℚ} (hx : 0 ≤ x) (ub : x ≤ (a:ℚ)/b) (r : ℕ) (hr : r ≤ N) :
    x^r / r.factorial ≤ (T r:ℚ) / 2^124 := by
  induction r with
  | zero =>
    rw [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast h.start
  | succ r ih =>
    have hp : (0:ℚ) < b := by exact_mod_cast h.pos
    have e := h.step r hr
    calc
      _ = x^r / (r.factorial:ℚ) * x / (r+1:ℚ) := by
        rw [pow_succ,Nat.factorial_succ]
        push_cast
        field_simp
      _ ≤ ((T r:ℚ) / 2^124) * ((a:ℚ)/b) / (r+1:ℚ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (ih (by omega)) ub hx (by positivity)) (by positivity)
      _ ≤ _ := by
        have hh : (T r:ℚ) * a ≤ (T (r+1):ℚ) * (b * (r+1:ℚ)) := by exact_mod_cast e
        field_simp
        linarith only [hh]


open Polynomial
variable {ι : Type} (S : Finset ι) (v start len : ι → ℕ) (T : ι → ℕ → ℕ)

/-- Entries that would exceed the recent-count limit are folded into the
last bin after extraction. This leaves a single shift per incoming state. -/
def tailWord :=
  ∑ i ∈ S, v i * (base ^ start i * ∑ r ∈ range (len i), T i r * base^r)

def tailCell (d : ℕ) :=
  ∑ i ∈ S, ∑ r ∈ range (len i), if start i+r=d then v i * T i r else 0

theorem tail_read (card : S.card ≤ 2^18) (size : ∀ i ∈ S, v i ≤ 2^104)
    (width : ∀ i ∈ S, len i ≤ 74) (cap : ∀ i ∈ S, ∀ r < len i, T i r ≤ 2^126)
    (d : ℕ) :
    limb base (tailWord S v start len T) d = tailCell S v start len T d := by
  let P : ℕ[X] := ∑ i ∈ S, ∑ r ∈ range (len i), C (v i * T i r) * X^(start i+r)
  have eq : P.eval base = tailWord S v start len T := by
    simp only [P,tailWord,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,pow_add,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have fit : P.eval 1 < base := by
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,one_pow,mul_one]
    have bound (i : ι) (hi : i ∈ S) :
        (∑ r ∈ range (len i), v i * T i r) ≤ 74*(2^104*2^126) := by
      refine le_trans (sum_le_sum fun r hr =>
        Nat.mul_le_mul (size i hi) (cap i hi r (mem_range.mp hr))) ?_
      simpa only [sum_const,card_range,smul_eq_mul] using
        Nat.mul_le_mul_right (2^104*2^126) (width i hi)
    refine lt_of_le_of_lt (sum_le_sum bound) ?_
    rw [sum_const,smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ card) (by decide +kernel)
  rw [←eq,polynomial_limb _ _ fit]
  simp only [P,tailCell,finsetSum_coeff,coeff_C_mul_X_pow,eq_comm]

theorem tail_price {q : ℕ} (endPos : ∀ i ∈ S, start i+len i ≤ q+1)
    (C : ℕ → ℚ) :
    (∑ d ∈ range (q+1), (tailCell S v start len T d:ℚ) * C d) =
    ∑ i ∈ S, ∑ r ∈ range (len i), (v i:ℚ) * T i r * C (start i+r) := by
  simp only [tailCell,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,
    sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have := endPos i hi
  have := mem_range.mp hr
  simp [sum_ite_eq,show start i+r < q+1 by omega]

#print axioms tail_read
#print axioms tail_price

#print axioms ExpTable.bound
end
end Uniform2754.Small.Packed.Columns.Directed

-- Uniform2754OrderedGapStateTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset
open _root_.Uniform2754.Small.Packed.Columns.Directed
noncomputable section
set_option maxHeartbeats 3000000

variable {ι : Type} (S : Finset ι) (v : ι → ℕ) (W : ι → Paired.Window) (cut : ι → ℕ)
    (n u a : ℕ)

def omitted (T : ι → ℕ → ℕ) (i : ι) (r : ℕ) := if r < cut i then 0 else T i r

theorem remainder_price {T : ι → ℕ → ℕ} {A B : ι → ℕ}
    (tab : ∀ i ∈ S, ExpTable (A i) (B i) (T i) (n-(W i).k-(W i).x))
    (rate : ∀ i ∈ S, 0 ≤ stateRate n u a (W i) ∧ stateRate n u a (W i) ≤ (A i:ℚ) / B i)
    (D : ℕ → ℚ) (pos : ∀ r, 0 ≤ D r)
    (limit : ∀ i ∈ S, recentCount (W i) ≤ n) :
    (∑ i ∈ S, state (v i) * remainder n u a (W i) (cut i) D) ≤
    (∑ d ∈ range (2*n+1), (tailCell S v (fun i => recentCount (W i))
      (fun i => n-(W i).k-(W i).x+1) (omitted cut T) d:ℚ) * D (min n d)) / 2^226 := by
  let f := fun i => recentCount (W i)
  let l := fun i => n-(W i).k-(W i).x+1
  have endPos (i) (hi : i ∈ S) : f i + l i ≤ 2*n+1 := by
    have := limit i hi
    unfold f l
    omega
  rw [tail_price S v f l (omitted cut T) endPos (fun d => D (min n d)),sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [remainder,mul_sum,sum_div]
  refine sum_le_sum fun r hr => ?_
  unfold omitted
  split
  · simp
  · have e := (tab i hi).bound (rate i hi).1 (rate i hi).2 r
      (Nat.le_of_lt_succ (mem_range.mp hr))
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right e (pos _)) (by unfold state;positivity)) ?_
    unfold state f
    exact le_of_eq (by ring)

#print axioms remainder_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
