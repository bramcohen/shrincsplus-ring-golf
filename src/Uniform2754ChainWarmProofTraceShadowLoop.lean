import Uniform2754ChainWarmProofTraceShadowRun

namespace WarmCore.Intake.Shadow.Loop
open Finset

def add (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (add f n) (f n)

def all (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && all p n

theorem add_eq (f : ℕ → ℕ) (n : ℕ) : add f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [add]
  | succ n ih => rw [add, ih, sum_range_succ]; rfl

theorem all_iff (p : ℕ → Bool) (n : ℕ) :
    all p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    rw [all, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn,h⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
      · exact hn
      · exact h i hi
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

def pair (r : ℕ) := Nat.div (Nat.add r 1) 2
def flag (r : ℕ) := Nat.sub r (Nat.sub (Nat.mul 2 (pair r)) 1)

/-- A flat loop traverses (0,0), (1,0), (1,1), ... in storage order. -/
theorem pairs (f : ℕ → ℕ) (M : ℕ) :
    add f (2*M+1) =
      ∑ c ∈ range (M+1), ∑ C ∈ range (min c 1+1), f (2*c-1+C) := by
  induction M with
  | zero => simp [add]
  | succ m ih =>
    rw [sum_range_succ, ← ih, show 2*(m+1)+1 = 2*m+1+1+1 by omega,
      add, add, min_eq_right (show 1 ≤ m+1 by omega), sum_range_succ, sum_range_one,
      show 2*(m+1)-1 = 2*m+1 by omega, Nat.add_zero]
    exact Nat.add_assoc _ _ _

theorem pair_eq {c C : ℕ} (h : C ≤ min c 1) : pair (2*c-1+C) = c := by
  change (2*c-1+C+1)/2 = c
  omega

theorem flag_eq {c C : ℕ} (h : C ≤ min c 1) : flag (2*c-1+C) = C := by
  change (2*c-1+C)-(2*pair (2*c-1+C)-1) = C
  rw [pair_eq h]
  omega

#print axioms pairs
#print axioms all_iff
end WarmCore.Intake.Shadow.Loop
