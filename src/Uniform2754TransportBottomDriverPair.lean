import Uniform2754TransportBottomDriverSpare
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Action
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 550
variable {K : Type} (w : Layout K) (E : K × Coord → Finset Label)
    (act : Action (K × Coord)) (x : K × Coord → Label)

/-- A non-middle step supplies its own input and output caps. -/
structure Pair where
  input : ℚ
  output : ℚ
  ni : 0 ≤ input
  no : 0 ≤ output
  cap : input ≤ f
  joint : input + output ≤ c

def middlePair : Pair :=
  ⟨Probe.ceiling, m, div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le,
   exact_limits.1,exact_limits.2.2.1,exact_limits.2.2.2.1⟩
def select (fallback : Pair) : Pair :=
  if live w E act x then middlePair else fallback
def other (fallback : Pair) : ℚ := if live w E act x then 0 else fallback.input

theorem split (fallback : Pair) :
    rent w E act x + other w E act x fallback = (select w E act x fallback).input := by
  unfold rent Probe.rent other select
  by_cases h : live w E act x <;> simp [h,middlePair]

theorem prices (fallback : Pair) :
    rent w E act x + other w E act x fallback ≤ f ∧
    rent w E act x + other w E act x fallback + (select w E act x fallback).output ≤ c := by
  rw [split]
  exact ⟨Pair.cap _,Pair.joint _⟩

variable {n : ℕ} (p : Fin n → Action (K × Coord)) (fallback : Fin n → Pair)
def side := ∑ i, other w E (p i) x (fallback i)

theorem side_le : side w E x p fallback ≤ refund w E p x := by
  rw [refund,le_sub_iff_add_le,add_comm,bill,side,←sum_add_distrib]
  refine (sum_le_sum (fun i _ => (prices w E (p i) x (fallback i)).1)).trans_eq ?_
  simp

theorem total :
    (bill w E p x + side w E x p fallback) +
      (∑ i, (select w E (p i) x (fallback i)).output) ≤ n*c := by
  rw [bill,side,←sum_add_distrib,←sum_add_distrib]
  refine (sum_le_sum (fun i _ => (prices w E (p i) x (fallback i)).2)).trans_eq ?_
  simp

#print axioms total
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Action

