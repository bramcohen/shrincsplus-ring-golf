import Uniform2752QuietSumCnt
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
def startN0 (P Q cw r : ℕ) : ℕ :=
 if (r + (P + cw)) % 2049 < 2048 ∧ ((r + (P + cw)) % 2049 < P ∨ P + Q ≤ (r + (P + cw)) % 2049)
 then 1 else 0
theorem cnt_one (b r : ℕ) : cnt b 1 r = if b % 2049 = r then 1 else 0 := by
 show (band b 1 r).card = _
 rw [band_eq_filter, Nat.Ico_succ_singleton, Finset.filter_singleton]
 split_ifs <;> simp
theorem cnt_wrap_hit (cw Q r : ℕ) (hcw : cw < Q) (hQ : Q ≤ 2049) (hr : r < 2049)
  (h : 2049 - cw ≤ r ∨ r < Q - cw) : cnt (2049 - cw) Q r = 1 := by
 show (band (2049 - cw) Q r).card = 1
 rw [band_eq_filter]
 rcases h with h | h
 · have e : (Finset.Ico (2049 - cw) (2049 - cw + Q)).filter (fun x => x % 2049 = r) = {r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    omega
   rw [e]
   exact Finset.card_singleton _
 · have e : (Finset.Ico (2049 - cw) (2049 - cw + Q)).filter (fun x => x % 2049 = r) = {r + 2049} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    omega
   rw [e]
   exact Finset.card_singleton _
theorem cnt_wrap_miss (cw Q r : ℕ) (hcw : cw < Q) (hQ : Q ≤ 2049) (hr : r < 2049)
  (h : ¬ (2049 - cw ≤ r ∨ r < Q - cw)) : cnt (2049 - cw) Q r = 0 := by
 show (band (2049 - cw) Q r).card = 0
 rw [band_eq_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
 intro x hx
 rw [Finset.mem_Ico] at hx
 omega
theorem start_zero (P Q cw : ℕ) (hcw : cw < Q) (hPQ : P + Q ≤ 2048) : startN0 P Q cw 0 = 0 := by
 unfold startN0
 rw [if_neg]
 omega
theorem start_le (P Q cw r : ℕ) : startN0 P Q cw r ≤ 1 := by
 unfold startN0
 split_ifs <;> omega
theorem start_cnt (P Q cw r : ℕ) (hQ : Q ≤ 2049) (hcw : cw < Q) (hPQ : P + Q ≤ 2048) (hr : r < 2049) :
  1 - startN0 P Q cw r = cnt (2049 - cw) Q r + cnt (2048 - (P + cw)) 1 r := by
 rw [cnt_one, Nat.mod_eq_of_lt (by omega : 2048 - (P + cw) < 2049)]
 unfold startN0
 by_cases h : 2049 - cw ≤ r ∨ r < Q - cw
 · rw [cnt_wrap_hit cw Q r hcw hQ hr h]
   split_ifs <;> omega
 · rw [cnt_wrap_miss cw Q r hcw hQ hr h]
   split_ifs <;> omega
#print axioms cnt_one
#print axioms cnt_wrap_hit
#print axioms start_zero
#print axioms start_cnt
end Short2755.Primary.RootGame.Alias29.Reentry
