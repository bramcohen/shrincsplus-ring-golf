import SignLogHeapRange2752

/-!
The capacity schedule of the lower frame heaps in closed form
(`docs/reduction/SignLogAtRequestTraversal2752.md`, "Static sites and layout" and
"The predicate I and Search").

Frames are indexed by `j < count l = 2N`. Frame 1 is the root and has no list. Internal frames are
`1 ≤ i < N`, with children `2i` and `2i+1`. `LogHeap.capacity l j` is constant on a few dyadic
intervals of `j`. Each sum below is split at those breakpoints and summed as (interval length) ×
(constant).

* `twin_cap`: both children of an internal frame have the same capacity (every breakpoint is even).
* `cap_sum`: the nonroot capacities sum to `total l`, which is `Offers.totalRecords l` (`C` in the
  note).
* `square_sum`: summing `capacity (2i) * capacity (2i+1)` over the internal frames gives
  `squares l`, which is `Offers.squares l` (`P`). So the nonroot part, over `2 ≤ i < N`, is
  `squares l - capacity l 2 ^ 2` (`P′`).

There are no hypotheses. Every check is a sum over fewer than 13 intervals.
-/

namespace Alias29.U2752.LogHeap.Schedule
open Signer.Scan.Attached (Layer)
open LowerFrames (choose count)
set_option autoImplicit false

/-- `C`, as `Offers.totalRecords`. -/
def total (l : Layer) : ℕ := choose l 98224 101520 101064
/-- `P`, as `Offers.squares`. -/
def squares (l : Layer) : ℕ := choose l 162441248 108655362 144058636

/-- A sum over `[a, c)` splits at `b`. -/
theorem split (f : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ j ∈ Finset.Ico a c, f j = ∑ j ∈ Finset.Ico a b, f j + ∑ j ∈ Finset.Ico b c, f j :=
  (Finset.sum_Ico_consecutive f hab hbc).symm

/-- A sum of a function that is constant on `[a, b)`. -/
theorem flat (f : ℕ → ℕ) (a b v : ℕ) (h : ∀ j, a ≤ j → j < b → f j = v) :
    ∑ j ∈ Finset.Ico a b, f j = (b - a) * v := by
  rw [Finset.sum_congr rfl (fun j hj => h j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2),
    Finset.sum_const,Nat.card_Ico,smul_eq_mul]

theorem twin_cap (l : Layer) (i : ℕ) : capacity l (2*i) = capacity l (2*i+1) := by
  have e : ∀ k, k % 2 = 0 → (2*i+1 < k ↔ 2*i < k) := fun k hk => by omega
  cases l <;> simp only [capacity,schedule,e 2 rfl,e 4 rfl,e 8 rfl,e 16 rfl,e 32 rfl,e 64 rfl,
    e 128 rfl,e 248 rfl,e 256 rfl,e 496 rfl,e 512 rfl,e 992 rfl,e 1024 rfl,e 1984 rfl]

set_option maxHeartbeats 3000000 in
theorem cap_sum (l : Layer) :
    ∑ j ∈ Finset.Ico 2 (count l), capacity l j = total l := by
  cases l
  · change ∑ j ∈ Finset.Ico 2 1024, capacity .ht2 j = 101064
    rw [split (capacity .ht2) (a := 2) (b := 4) (c := 1024) (by decide) (by decide),
      split (capacity .ht2) (a := 4) (b := 8) (c := 1024) (by decide) (by decide),
      split (capacity .ht2) (a := 8) (b := 16) (c := 1024) (by decide) (by decide),
      split (capacity .ht2) (a := 16) (b := 32) (c := 1024) (by decide) (by decide),
      split (capacity .ht2) (a := 32) (b := 64) (c := 1024) (by decide) (by decide),
      split (capacity .ht2) (a := 64) (b := 128) (c := 1024) (by decide) (by decide),
      split (capacity .ht2) (a := 128) (b := 256) (c := 1024) (by decide) (by decide),
      split (capacity .ht2) (a := 256) (b := 512) (c := 1024) (by decide) (by decide),
      flat (capacity .ht2) 2 4 10988 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht2) 4 8 2482 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht2) 8 16 1237 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht2) 16 32 458 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht2) 32 64 293 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht2) 64 128 135 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht2) 128 256 105 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht2) 256 512 64 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht2) 512 1024 8 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg])]
  · change ∑ j ∈ Finset.Ico 2 1984, capacity .ht1 j = 101520
    rw [split (capacity .ht1) (a := 2) (b := 4) (c := 1984) (by decide) (by decide),
      split (capacity .ht1) (a := 4) (b := 8) (c := 1984) (by decide) (by decide),
      split (capacity .ht1) (a := 8) (b := 16) (c := 1984) (by decide) (by decide),
      split (capacity .ht1) (a := 16) (b := 32) (c := 1984) (by decide) (by decide),
      split (capacity .ht1) (a := 32) (b := 64) (c := 1984) (by decide) (by decide),
      split (capacity .ht1) (a := 64) (b := 128) (c := 1984) (by decide) (by decide),
      split (capacity .ht1) (a := 128) (b := 248) (c := 1984) (by decide) (by decide),
      split (capacity .ht1) (a := 248) (b := 256) (c := 1984) (by decide) (by decide),
      split (capacity .ht1) (a := 256) (b := 496) (c := 1984) (by decide) (by decide),
      split (capacity .ht1) (a := 496) (b := 992) (c := 1984) (by decide) (by decide),
      flat (capacity .ht1) 2 4 9270 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 4 8 2283 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 8 16 1185 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 16 32 627 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 32 64 344 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 64 128 140 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 128 248 81 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 248 256 81 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 256 496 69 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 496 992 9 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht1) 992 1984 3 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg])]
  · change ∑ j ∈ Finset.Ico 2 1024, capacity .ht0 j = 98224
    rw [split (capacity .ht0) (a := 2) (b := 4) (c := 1024) (by decide) (by decide),
      split (capacity .ht0) (a := 4) (b := 8) (c := 1024) (by decide) (by decide),
      split (capacity .ht0) (a := 8) (b := 16) (c := 1024) (by decide) (by decide),
      split (capacity .ht0) (a := 16) (b := 32) (c := 1024) (by decide) (by decide),
      split (capacity .ht0) (a := 32) (b := 64) (c := 1024) (by decide) (by decide),
      split (capacity .ht0) (a := 64) (b := 128) (c := 1024) (by decide) (by decide),
      split (capacity .ht0) (a := 128) (b := 256) (c := 1024) (by decide) (by decide),
      split (capacity .ht0) (a := 256) (b := 512) (c := 1024) (by decide) (by decide),
      flat (capacity .ht0) 2 4 11800 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht0) 4 8 2540 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht0) 8 16 1214 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht0) 16 32 448 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht0) 32 64 293 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht0) 64 128 129 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht0) 128 256 74 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht0) 256 512 64 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (capacity .ht0) 512 1024 8 (by
        intro j lo hi
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg])]

/-- The product of the two child capacities of frame `i`. -/
def pair (l : Layer) (i : ℕ) : ℕ := capacity l (2*i) * capacity l (2*i+1)

set_option maxHeartbeats 3000000 in
theorem square_sum (l : Layer) :
    ∑ i ∈ Finset.Ico 1 (count l / 2), pair l i = squares l := by
  cases l
  · change ∑ i ∈ Finset.Ico 1 512, pair .ht2 i = 144058636
    rw [split (pair .ht2) (a := 1) (b := 2) (c := 512) (by decide) (by decide),
      split (pair .ht2) (a := 2) (b := 4) (c := 512) (by decide) (by decide),
      split (pair .ht2) (a := 4) (b := 8) (c := 512) (by decide) (by decide),
      split (pair .ht2) (a := 8) (b := 16) (c := 512) (by decide) (by decide),
      split (pair .ht2) (a := 16) (b := 32) (c := 512) (by decide) (by decide),
      split (pair .ht2) (a := 32) (b := 64) (c := 512) (by decide) (by decide),
      split (pair .ht2) (a := 64) (b := 128) (c := 512) (by decide) (by decide),
      split (pair .ht2) (a := 128) (b := 256) (c := 512) (by decide) (by decide),
      flat (pair .ht2) 1 2 120736144 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht2) 2 4 6160324 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht2) 4 8 1530169 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht2) 8 16 209764 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht2) 16 32 85849 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht2) 32 64 18225 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht2) 64 128 11025 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht2) 128 256 4096 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht2) 256 512 64 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg])]
  · change ∑ i ∈ Finset.Ico 1 992, pair .ht1 i = 108655362
    rw [split (pair .ht1) (a := 1) (b := 2) (c := 992) (by decide) (by decide),
      split (pair .ht1) (a := 2) (b := 4) (c := 992) (by decide) (by decide),
      split (pair .ht1) (a := 4) (b := 8) (c := 992) (by decide) (by decide),
      split (pair .ht1) (a := 8) (b := 16) (c := 992) (by decide) (by decide),
      split (pair .ht1) (a := 16) (b := 32) (c := 992) (by decide) (by decide),
      split (pair .ht1) (a := 32) (b := 64) (c := 992) (by decide) (by decide),
      split (pair .ht1) (a := 64) (b := 124) (c := 992) (by decide) (by decide),
      split (pair .ht1) (a := 124) (b := 128) (c := 992) (by decide) (by decide),
      split (pair .ht1) (a := 128) (b := 248) (c := 992) (by decide) (by decide),
      split (pair .ht1) (a := 248) (b := 496) (c := 992) (by decide) (by decide),
      flat (pair .ht1) 1 2 85932900 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 2 4 5212089 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 4 8 1404225 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 8 16 393129 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 16 32 118336 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 32 64 19600 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 64 124 6561 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 124 128 6561 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 128 248 4761 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 248 496 81 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht1) 496 992 9 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg])]
  · change ∑ i ∈ Finset.Ico 1 512, pair .ht0 i = 162441248
    rw [split (pair .ht0) (a := 1) (b := 2) (c := 512) (by decide) (by decide),
      split (pair .ht0) (a := 2) (b := 4) (c := 512) (by decide) (by decide),
      split (pair .ht0) (a := 4) (b := 8) (c := 512) (by decide) (by decide),
      split (pair .ht0) (a := 8) (b := 16) (c := 512) (by decide) (by decide),
      split (pair .ht0) (a := 16) (b := 32) (c := 512) (by decide) (by decide),
      split (pair .ht0) (a := 32) (b := 64) (c := 512) (by decide) (by decide),
      split (pair .ht0) (a := 64) (b := 128) (c := 512) (by decide) (by decide),
      split (pair .ht0) (a := 128) (b := 256) (c := 512) (by decide) (by decide),
      flat (pair .ht0) 1 2 139240000 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht0) 2 4 6451600 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht0) 4 8 1473796 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht0) 8 16 200704 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht0) 16 32 85849 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht0) 32 64 16641 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht0) 64 128 5476 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht0) 128 256 4096 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg]),
      flat (pair .ht0) 256 512 64 (by
        intro j lo hi
        rw [pair, ← twin_cap]
        simp (disch := omega) only [capacity, schedule, if_pos, if_neg])]

/-- The nonroot comparison allowance `P′`: the internal frames below the root. -/
theorem nonroot_squares (l : Layer) :
    ∑ i ∈ Finset.Ico 2 (count l / 2), pair l i = squares l - capacity l 2 ^ 2 := by
  have e := square_sum l
  have c : count l / 2 ≥ 2 := by cases l <;> decide
  rw [split (pair l) (a := 1) (b := 2) (by decide) c,
    show Finset.Ico (1 : ℕ) 2 = {1} by decide, Finset.sum_singleton] at e
  have : pair l 1 = capacity l 2 ^ 2 := by
    rw [pair,← twin_cap l 1]; ring
  omega

#print axioms split
#print axioms flat
#print axioms twin_cap
#print axioms cap_sum
#print axioms square_sum
#print axioms nonroot_squares

end Alias29.U2752.LogHeap.Schedule
