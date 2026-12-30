import SignLogCapLowerAccount2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter.Account
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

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

#print axioms raise_sum
#print axioms scan_cost
#print axioms Valid.scan_more
end Alias29.U2752.LogHeap.Meter.Account
