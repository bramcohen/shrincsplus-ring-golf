import Uniform2752QuietSumCnt
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
theorem cnt_up_hit (r : ℕ) (hr : r ≤ 2) : cnt 2049 3 r = 1 := by
 show (band 2049 3 r).card = 1
 rw [band_eq_filter]
 have h : (Finset.Ico 2049 (2049 + 3)).filter (fun x => x % 2049 = r) = {2049 + r} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
  omega
 rw [h]
 exact Finset.card_singleton _
theorem cnt_up_miss (r : ℕ) (h1 : 2 < r) (h2 : r < 2049) : cnt 2049 3 r = 0 := by
 show (band 2049 3 r).card = 0
 rw [band_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
 intro x hx
 rw [Finset.mem_Ico] at hx
 omega
theorem cnt_dn_hit (r : ℕ) (hr : r = 0 ∨ r = 2047 ∨ r = 2048) : cnt 2047 3 r = 1 := by
 show (band 2047 3 r).card = 1
 rw [band_eq_filter]
 rcases hr with h | h | h
 · have e : (Finset.Ico 2047 (2047 + 3)).filter (fun x => x % 2049 = r) = {2049} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    omega
   rw [e]
   exact Finset.card_singleton _
 · have e : (Finset.Ico 2047 (2047 + 3)).filter (fun x => x % 2049 = r) = {2047} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    omega
   rw [e]
   exact Finset.card_singleton _
 · have e : (Finset.Ico 2047 (2047 + 3)).filter (fun x => x % 2049 = r) = {2048} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    omega
   rw [e]
   exact Finset.card_singleton _
theorem cnt_dn_miss (r : ℕ) (h1 : r ≠ 0) (h2 : r < 2047) : cnt 2047 3 r = 0 := by
 show (band 2047 3 r).card = 0
 rw [band_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
 intro x hx
 rw [Finset.mem_Ico] at hx
 omega
#print axioms cnt_up_hit
#print axioms cnt_up_miss
#print axioms cnt_dn_hit
#print axioms cnt_dn_miss
end Short2755.Primary.RootGame.Alias29.Reentry
