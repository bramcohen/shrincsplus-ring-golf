import Alias29Header
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
namespace Alias29.Header
open Finset
variable {q : ℕ} (s : Stream q)
set_option maxHeartbeats 450000

def Rooted (U : ℕ) : Prop :=
  s.z < 2*U ∧ ∀ j, ∀ x ∈ s.V j, x < 2^j*(2*U)

theorem no_key {U : ℕ} (hr : Rooted s U) (j c : ℕ)
    (hc : c ≤ 2^j) (h : 2^j*(2*U) ≤ 1024) : key s j c ∉ s.V j := by
  have hb := Nat.mul_le_mul_left (2^j) hr.1
  rw [Nat.mul_succ] at hb
  intro m
  have hm := hr.2 _ _ m
  unfold key at hm
  omega

theorem filled {U : ℕ} (hr : Rooted s U) (hu : U ≤ 64) {j : ℕ} (hj : j ≤ 4) :
    ∀ y : ℕ, y ∈ alive s j ↔ y < 2^j := by
  induction j with
  | zero => simp [alive]
  | succ j ih =>
    intro y
    refine ⟨fun h => size s h, fun h => (step s).mpr ?_⟩
    rw [Nat.pow_succ] at h
    have h1 : 2^j*(2*U) ≤ 1024 :=
      le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show j ≤ 3 by omega)) (show 2*U ≤ 128 by omega)) (by decide)
    unfold cut
    rw [if_pos (by omega)]
    exact ⟨(ih (by omega) _).mpr (by omega), no_key s hr j _ (by omega) h1⟩

def hot (c : ℕ) : ℕ := if key s 4 c ∈ s.V 4 then 1 else 0
def interiors := ∑ i ∈ range 15, hot s (i+1)
def ends := hot s 0 + hot s 16

theorem small_empty {U : ℕ} (hr : Rooted s U) (hu : U ≤ 32) (c : ℕ) (hc : c ≤ 16) :
    hot s c = 0 := by
  exact if_neg (no_key s hr 4 c hc (show 16*(2*U) ≤ 1024 by omega))

attribute [local irreducible] alive
theorem pattern {U : ℕ} (hr : Rooted s U) (hu : U ≤ 64) (i : ℕ) :
    i ∈ alive s 5 ↔ i < 32 ∧ hot s ((i+1)/2) = 0 := by
  rw [step, filled s hr hu (j:=4) (by decide)]
  unfold cut hot
  rw [if_pos (by decide)]
  by_cases h : key s 4 ((i+1)/2) ∈ s.V 4 <;> simp [h]; omega

def startRun (f : ℕ → ℕ) (i : ℕ) :=
  if f i = 0 ∧ (i = 0 ∨ f (i-1) = 1) then 1 else 0

theorem paired (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2*n+1), f ((i+1)/2) = f 0 + 2*∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ, show (2*n+1+1+1)/2=n+1 by omega, show (2*n+1+1)/2=n+1 by omega]
    omega

theorem pairs32 (f : ℕ → ℕ) :
    ∑ i ∈ range 32, f ((i+1)/2) = 2*(∑ i ∈ range 15, f (i+1)) + (f 0 + f 16) := by
  rw [sum_range_succ, paired f 15, show (31+1)/2 = 16 by decide]
  omega

theorem runs32 (f : ℕ → ℕ) :
    ∑ i ∈ range 32, startRun (fun i => f ((i+1)/2)) i =
    ∑ i ∈ range 17, startRun f i := by
  have h (n : ℕ) : ∑ i ∈ range (2*n+1), startRun (fun i => f ((i+1)/2)) i =
      ∑ i ∈ range (n+1), startRun f i := by
    induction n with
    | zero => simp [startRun]
    | succ n ih =>
      rw [show 2*(n+1)+1=2*n+1+1+1 by omega, sum_range_succ, sum_range_succ,
        ih, sum_range_succ (n:=n+1)]
      rw [Nat.add_assoc]
      congr 1
      unfold startRun
      simp only [show (2*n+1+1+1)/2=n+1 by omega, show (2*n+1+1)/2=n+1 by omega,
        show (2*n+1+1-1+1)/2=n+1 by omega, show (2*n+1)/2=n by omega, Nat.add_sub_cancel]
      by_cases hx : f (n+1) = 0 <;> simp [hx]
  rw [sum_range_succ, h 15, sum_range_succ (n:=16)]
  congr 1
  simp [startRun]

theorem count32 {U : ℕ} (hr : Rooted s U) (hu : U ≤ 64) :
    (alive s 5).card + 2*interiors s + ends s = 32 := by
  have hp : alive s 5 = (range 32).filter (fun i => hot s ((i+1)/2) = 0) := by
    ext i
    rw [pattern s hr hu, mem_filter, mem_range]
  have id1 (t : Finset ℕ) : t.card = ∑ _i ∈ t, (1:ℕ) := by simp
  rw [hp, Nat.add_assoc, interiors, ends, ← pairs32, id1, sum_filter, ← sum_add_distrib]
  have eq : ∀ i, (if hot s ((i+1)/2) = 0 then 1 else 0) + hot s ((i+1)/2) = 1 := by
    intro i
    unfold hot
    split <;> decide
  simp_rw [eq]
  simp
end Alias29.Header
