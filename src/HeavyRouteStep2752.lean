import HeavyRouteRadix2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

abbrev Row := ℤ → ℤ → ℕ

def lookup (r : ℤ) (f : ℤ → ℕ) : ℕ :=
  match r with
  | .ofNat 0 => f 0
  | .ofNat (n+1) => f (.ofNat (n+1))
  | .negSucc n => f (.negSucc n)

theorem lookup_eq (r : ℤ) (f : ℤ → ℕ) : lookup r f = f r := by
  cases r with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

def step (h : ℕ) (F : ℕ → ℕ) (next : Row) (l r : ℤ) :=
  ((List.range h).map fun i => if Cover.legal h l r i then
    (if edge h r i = size h then F i else 0) +
      radix * (lookup (edge h r i) (next r) % radix^44) else 0).sum

theorem recurrence (h : ℕ) (F : ℕ → ℕ) (l r : ℤ) (n : ℕ) :
    series h F l r (n+1) = fee h F 0 l r +
      radix * ∑ i ∈ range h, if Cover.legal h l r i then series h F r (edge h r i) n else 0 := by
  unfold series
  rw [sum_range_succ',add_comm,pow_zero,mul_one]
  congr 1
  simp_rw [fee, sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : Cover.legal h l r i
  · simp only [a,if_true,mul_sum,pow_succ]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp [a]

def Valid (h : ℕ) (F : ℕ → ℕ) (lo : ℤ) (row : Row) : Prop :=
  ∀ l r, lo ≤ r → r ≤ size h → row l r = series h F l r 45

theorem step_valid {h : ℕ} {F : ℕ → ℕ} (ok : fits h F)
    (l r : ℤ) {next : Row} (v : Valid h F (r+1) next) :
    step h F next l r = series h F l r 45 := by
  rw [step,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    recurrence h F l r 44,fee,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : Cover.legal h l r i
  · have lt : r < edge h r i := a.2.2
    rw [if_pos a,if_pos a,if_pos a,lookup_eq,v r _ (by omega) (min_le_left _ _),
      low ok _ _ 44 45 (by decide) (by decide)]
  simp [a]

#print axioms lookup_eq
#print axioms recurrence
#print axioms step_valid
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
