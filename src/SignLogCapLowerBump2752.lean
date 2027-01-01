import SignLogCapLowerAccrue2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter.Account
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {l : Layer} {a : Account} {i j d : ℕ}

def bump (a : Account) (i : ℕ) : Account :=
  ⟨fun k => if k = i then a.len k + 1 else a.len k,a.swept⟩

theorem Valid.bump_one (h : Valid l a) (lt : a.len i < capacity l i) :
    Valid l (a.bump i) := by
  refine ⟨?_,h.scans⟩
  intro k lo hi
  by_cases eq : k = i
  · subst k; simpa [bump] using Nat.succ_le_of_lt lt
  · simpa [bump,eq] using h.length k lo hi

theorem pair_mem (lo : 2 ≤ i) (hi : i < count l) : i/2 ∈ pairs l := by
  rw [pairs,mem_Ico]
  cases l <;> simp only [count,LowerFrames.choose] at hi ⊢ <;> omega

theorem bump_sum (a : Account) (s : Finset ℕ) (f : ℕ → ℕ)
    (step : f (a.len i + 1) = f (a.len i) + d) :
    (∑ k ∈ s, (f ((a.bump i).len (2*k)) + f ((a.bump i).len (2*k+1)))) =
      (∑ k ∈ s, (f (a.len (2*k)) + f (a.len (2*k+1)))) +
      if i/2 ∈ s then d else 0 := by
  apply raise_sum
  · rcases show 2*(i/2) = i ∨ 2*(i/2)+1 = i by omega with even | odd
    · have h : 2*(i/2)+1 ≠ i := by omega
      simp only [bump,if_neg h,if_pos even]
      rw [even,step]
      omega
    · have h : 2*(i/2) ≠ i := by omega
      simp only [bump,if_neg h,if_pos odd]
      rw [odd,step,Nat.add_assoc]
  · intro k ne
    have h : 2*k ≠ i := by omega
    have q : 2*k+1 ≠ i := by omega
    simp only [bump,if_neg h,if_neg q]

theorem bump_total (a : Account) (lo : 2 ≤ i) (hi : i < count l) :
    total l (a.bump i) = total l a + 1 := by
  have eq := bump_sum (i := i) (d := 1) a (pairs l) (fun n => n) rfl
  rw [if_pos (pair_mem lo hi)] at eq
  exact eq

#print axioms Valid.bump_one
#print axioms bump_sum
#print axioms bump_total
end Alias29.U2752.LogHeap.Meter.Account
