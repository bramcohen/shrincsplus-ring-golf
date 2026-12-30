import SignLogCapLowerBump2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter.Account
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {l : Layer} {a : Account} {i : ℕ}

theorem split_cost (l : Layer) (a : Account) :
    cost l a =
      4*(∑ k ∈ below l, a.swept k) +
      7*(∑ k ∈ below l, (tri (a.len (2*k)) + tri (a.len (2*k+1)))) +
      2560*(a.len 2 + a.len 3) + 512*total l a := by
  rw [cost,sum_add_distrib,← mul_sum,← mul_sum]
  omega

def price (a : Account) (i : ℕ) := 512 + if i < 4 then 2560 else 7*a.len i

theorem bump_cost (a : Account) (lo : 2 ≤ i) (hi : i < count l) :
    cost l (a.bump i) = cost l a + a.price i := by
  have change := bump_sum (i := i) a (below l) tri (tri_step _)
  have eq : (∑ k ∈ below l, (a.bump i).swept k) = ∑ k ∈ below l, a.swept k := rfl
  rw [split_cost,split_cost,change,eq,bump_total a lo hi,price]
  by_cases early : i < 4
  · have small : i/2 ∉ below l := by rw [below,mem_Ico]; omega
    rw [if_neg small,if_pos early]
    rcases show i = 2 ∨ i = 3 by omega with rfl|rfl <;> simp [bump] <;> omega
  · have high := (mem_Ico.mp (pair_mem lo hi)).2
    have late : i/2 ∈ below l := mem_Ico.mpr ⟨by omega,high⟩
    rw [if_pos late,if_neg early]
    have left : 2 ≠ i := by omega
    have right : 3 ≠ i := by omega
    simp only [bump,if_neg left,if_neg right]
    omega

theorem available (h : Valid l a) (lo : 2 ≤ i) (hi : i < count l)
    (free : a.len i < capacity l i) :
    2*total l a + 2 ≤ 2*slots l ∧
    cost l a + a.price i + 252*slots l ≤ work l := by
  have next := (h.bump_one free).budget
  rw [bump_total a lo hi,bump_cost a lo hi] at next
  omega

#print axioms split_cost
#print axioms bump_cost
#print axioms available
end Alias29.U2752.LogHeap.Meter.Account
