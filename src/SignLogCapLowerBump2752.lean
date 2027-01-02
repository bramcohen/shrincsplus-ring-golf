import SignLogCapLowerAccount2752

namespace Alias29.U2752.LogHeap.Meter.Account
set_option maxHeartbeats 1800000

section
open Signer.Scan.Attached (Layer)
open Finset
variable {l : Layer} {a : Account} {i j d : ℕ}

theorem raise_sum {s : Finset ℕ} {f g : ℕ → ℕ}
    (change : g j = f j + d) (same : ∀ k, k ≠ j → g k = f k) :
    ∑ k ∈ s, g k = ∑ k ∈ s, f k + if j ∈ s then d else 0 := by
  by_cases p : j ∈ s
  · have reset : ∑ k ∈ s.erase j, g k = ∑ k ∈ s.erase j, f k :=
      sum_congr rfl (fun k hk => same k (mem_erase.mp hk).1)
    rw [← sum_erase_add _ _ p,← sum_erase_add s f p,reset,change,if_pos p,Nat.add_assoc]
  · rw [if_neg p,Nat.add_zero]
    exact sum_congr rfl (fun k hk => same k (by rintro rfl; contradiction))

def scan (a : Account) (j d : ℕ) : Account :=
  ⟨a.len,fun k => if k = j then a.swept k + d else a.swept k⟩

theorem scan_cost (hj : j ∈ below l) (d : ℕ) :
    cost l (a.scan j d) = cost l a + 4*d := by
  let w (x : Account) (k : ℕ) :=
    4*x.swept k + 7*(tri (x.len (2*k)) + tri (x.len (2*k+1)))
  have eq := raise_sum (s := below l) (j := j) (f := w a) (g := w (a.scan j d))
    (d := 4*d) (by simp only [w,scan,↓reduceIte]; omega)
    (by intro k h; simp [w,scan,h])
  rw [if_pos hj] at eq
  change (∑ k ∈ below l, w (a.scan j d) k) + 10*(256*(a.len 2 + a.len 3)) +
      512*total l a =
    (∑ k ∈ below l, w a k) + 10*(256*(a.len 2 + a.len 3)) + 512*total l a + 4*d
  rw [eq]
  omega

theorem Valid.scan_more (h : Valid l a) (fits : a.swept j + d ≤ side l j ^ 2) :
    Valid l (a.scan j d) := by
  refine ⟨h.length,?_⟩
  intro k hk
  by_cases eq : k = j
  · subst k; simpa [scan] using fits
  · simpa [scan,eq] using h.scans k hk
end

section
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open Finset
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
end

end Alias29.U2752.LogHeap.Meter.Account
