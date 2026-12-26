import Uniform2752QuietSumCnt

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): twenty-sixth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the three consecutive offsets receiving the excluded mass: `0, 1, 2` for target bit `0` and `0, -1, -2` for target bit `1`).
Statement first. For the length-3 integer bands starting at `2049` and `2047` (residues `0, 1, 2` and `2047, 2048, 0`):
`cnt_up_hit`: `r ≤ 2 → cnt 2049 3 r = 1`; `cnt_up_miss`: `2 < r → r < 2049 → cnt 2049 3 r = 0`;
`cnt_dn_hit`: `r = 0 ∨ r = 2047 ∨ r = 2048 → cnt 2047 3 r = 1`; `cnt_dn_miss`: `r ≠ 0 → r < 2047 → cnt 2047 3 r = 0`.
The hypotheses are jointly satisfiable (any such `r`). -/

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
