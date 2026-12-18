import Mathlib.Tactic
namespace Alias29.Radix
open Finset
open scoped Classical
set_option maxHeartbeats 2000000
variable (R : ℕ)
def encode (n : ℕ) (p : ℕ → ℕ) := ∑ j ∈ range n, p j * R^j
def unpack (z : ℕ) : ℕ → ℕ
  | 0 => z % R
  | n+1 => unpack (z/R) n

theorem extract (hr : 0 < R) (l : ℕ) (a : ℕ → ℕ) (ha : ∀ n < l, a n < R)
    (n : ℕ) (hn : n < l) : unpack R (encode R l a) n = a n := by
  induction l generalizing a n with
  | zero => omega
  | succ l ih =>
    have head : encode R (l+1) a = a 0 + R * encode R l (fun i => a (i+1)) := by
      unfold encode
      rw [sum_range_succ',mul_sum,add_comm]
      simp only [pow_zero,mul_one,pow_succ]
      exact congrArg (a 0 + ·) (sum_congr rfl fun _ _ => by ring)
    rw [head]
    have h := ha 0 (by omega)
    cases n with
    | zero => rw [unpack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    | succ n =>
      rw [unpack,Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt h,zero_add]
      exact ih (fun i => a (i+1)) (fun i hi => ha _ (by omega)) n (by omega)

variable {S : Type} [Fintype S] (wt degree : S → ℕ)
def atDegree (n : ℕ) := ∑ s ∈ univ.filter (fun s => degree s = n), wt s
def pack := ∑ s, wt s * R ^ degree s

theorem recover (l : ℕ) (hl : ∀ s, degree s < l) (hr : (∑ s, wt s) < R)
    (n : ℕ) (hn : n < l) :
    unpack R (pack R wt degree) n = atDegree wt degree n := by
  have all : ∀ s ∈ univ, degree s ∈ range l := fun s _ => mem_range.mpr (hl s)
  have p : pack R wt degree = encode R l (atDegree wt degree) := by
    rw [pack,← sum_fiberwise_of_maps_to all, encode]
    apply sum_congr rfl
    intro j _
    rw [atDegree,sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [p]
  refine extract R (Nat.zero_le _ |>.trans_lt hr) l _ ?_ _ hn
  intro i _
  exact lt_of_le_of_lt (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) hr
#print axioms recover
end Alias29.Radix
