import Uniform2752QuietSumCnt

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): thirtieth step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
"at `t = a` the unreduced locations of all prefixes fill `[0, 2048)` once ... `D_a` is the indicator of the target-start interval of
length `2^a` together with one missing site, `2048`, translated to the target frame").
Statement first. With `P = z * 2^a`, `Q = 2^a`, target location `y = P + cw` (`cw < Q`), the start count at difference `r` is
`startN0 P Q cw r = 1` if the location `l = (r + (P + cw)) % 2049` satisfies `l < 2048` and `l ∉ [P, P + Q)`, and `0` otherwise.
`cnt_one`: `cnt b 1 r = if b % 2049 = r then 1 else 0`.
`cnt_wrap_hit` / `cnt_wrap_miss`: for `cw < Q ≤ 2049`, `r < 2049`, `cnt (2049 - cw) Q r` is `1` if `2049 - cw ≤ r ∨ r < Q - cw`, else `0`.
`start_zero`: `P + Q ≤ 2048`, `cw < Q` give `startN0 P Q cw 0 = 0`. `start_le`: `startN0 P Q cw r ≤ 1`.
`start_cnt`: `Q ≤ 2049`, `cw < Q`, `P + Q ≤ 2048`, `r < 2049` give
`1 - startN0 P Q cw r = cnt (2049 - cw) Q r + cnt (2048 - (P + cw)) 1 r`.
The hypotheses are jointly satisfiable (for example `P = 0`, `Q = 1`, `cw = 0`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Start counts at signed difference `r`: one prefix per location in `[0, 2048)` outside the target-start interval. -/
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
