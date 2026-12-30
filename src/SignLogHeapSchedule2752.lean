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

theorem cap_sum (l : Layer) :
    ∑ j ∈ Finset.Ico 2 (count l), capacity l j = total l := by
  cases l
  · change ∑ j ∈ Finset.Ico 2 1024, capacity .ht2 j = 101064
    rw [split _ (b := 4) (by omega) (by omega),split _ (a := 4) (b := 8) (by omega) (by omega),
      split _ (a := 8) (b := 16) (by omega) (by omega),
      split _ (a := 16) (b := 32) (by omega) (by omega),
      split _ (a := 32) (b := 64) (by omega) (by omega),
      split _ (a := 64) (b := 128) (by omega) (by omega),
      split _ (a := 128) (b := 256) (by omega) (by omega),
      split _ (a := 256) (b := 512) (by omega) (by omega),
      flat _ 2 4 10988 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 4 8 2482 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 8 16 1237 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 16 32 458 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 32 64 293 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 64 128 135 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 128 256 105 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 256 512 64 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 512 1024 8 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl))]
  · change ∑ j ∈ Finset.Ico 2 1984, capacity .ht1 j = 101520
    rw [split _ (b := 4) (by omega) (by omega),split _ (a := 4) (b := 8) (by omega) (by omega),
      split _ (a := 8) (b := 16) (by omega) (by omega),
      split _ (a := 16) (b := 32) (by omega) (by omega),
      split _ (a := 32) (b := 64) (by omega) (by omega),
      split _ (a := 64) (b := 128) (by omega) (by omega),
      split _ (a := 128) (b := 256) (by omega) (by omega),
      split _ (a := 256) (b := 496) (by omega) (by omega),
      split _ (a := 496) (b := 992) (by omega) (by omega),
      flat _ 2 4 9270 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 4 8 2283 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 8 16 1185 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 16 32 627 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 32 64 344 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 64 128 140 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 128 256 81 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 256 496 69 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 496 992 9 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 992 1984 3 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl))]
  · change ∑ j ∈ Finset.Ico 2 1024, capacity .ht0 j = 98224
    rw [split _ (b := 4) (by omega) (by omega),split _ (a := 4) (b := 8) (by omega) (by omega),
      split _ (a := 8) (b := 16) (by omega) (by omega),
      split _ (a := 16) (b := 32) (by omega) (by omega),
      split _ (a := 32) (b := 64) (by omega) (by omega),
      split _ (a := 64) (b := 128) (by omega) (by omega),
      split _ (a := 128) (b := 256) (by omega) (by omega),
      split _ (a := 256) (b := 512) (by omega) (by omega),
      flat _ 2 4 11800 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 4 8 2540 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 8 16 1214 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 16 32 448 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 32 64 293 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 64 128 129 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 128 256 74 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 256 512 64 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 512 1024 8 (by intro j lo hi; simp (disch := omega) only [capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl))]

/-- The product of the two child capacities of frame `i`. -/
def pair (l : Layer) (i : ℕ) : ℕ := capacity l (2*i) * capacity l (2*i+1)


theorem square_sum (l : Layer) :
    ∑ i ∈ Finset.Ico 1 (count l / 2), pair l i = squares l := by
  cases l
  · change ∑ i ∈ Finset.Ico 1 512, pair .ht2 i = 144058636
    rw [split _ (b := 2) (by omega) (by omega),split _ (a := 2) (b := 4) (by omega) (by omega),
      split _ (a := 4) (b := 8) (by omega) (by omega),
      split _ (a := 8) (b := 16) (by omega) (by omega),
      split _ (a := 16) (b := 32) (by omega) (by omega),
      split _ (a := 32) (b := 64) (by omega) (by omega),
      split _ (a := 64) (b := 128) (by omega) (by omega),
      split _ (a := 128) (b := 256) (by omega) (by omega),
      flat _ 1 2 (10988*10988) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 2 4 (2482*2482) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 4 8 (1237*1237) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 8 16 (458*458) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 16 32 (293*293) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 32 64 (135*135) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 64 128 (105*105) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 128 256 (64*64) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 256 512 (8*8) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl))]
  · change ∑ i ∈ Finset.Ico 1 992, pair .ht1 i = 108655362
    rw [split _ (b := 2) (by omega) (by omega),split _ (a := 2) (b := 4) (by omega) (by omega),
      split _ (a := 4) (b := 8) (by omega) (by omega),
      split _ (a := 8) (b := 16) (by omega) (by omega),
      split _ (a := 16) (b := 32) (by omega) (by omega),
      split _ (a := 32) (b := 64) (by omega) (by omega),
      split _ (a := 64) (b := 128) (by omega) (by omega),
      split _ (a := 128) (b := 248) (by omega) (by omega),
      split _ (a := 248) (b := 496) (by omega) (by omega),
      flat _ 1 2 (9270*9270) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 2 4 (2283*2283) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 4 8 (1185*1185) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 8 16 (627*627) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 16 32 (344*344) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 32 64 (140*140) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 64 128 (81*81) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 128 248 (69*69) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 248 496 (9*9) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 496 992 (3*3) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl))]
  · change ∑ i ∈ Finset.Ico 1 512, pair .ht0 i = 162441248
    rw [split _ (b := 2) (by omega) (by omega),split _ (a := 2) (b := 4) (by omega) (by omega),
      split _ (a := 4) (b := 8) (by omega) (by omega),
      split _ (a := 8) (b := 16) (by omega) (by omega),
      split _ (a := 16) (b := 32) (by omega) (by omega),
      split _ (a := 32) (b := 64) (by omega) (by omega),
      split _ (a := 64) (b := 128) (by omega) (by omega),
      split _ (a := 128) (b := 256) (by omega) (by omega),
      flat _ 1 2 (11800*11800) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 2 4 (2540*2540) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 4 8 (1214*1214) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 8 16 (448*448) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 16 32 (293*293) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 32 64 (129*129) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 64 128 (74*74) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),flat _ 128 256 (64*64) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl)),
      flat _ 256 512 (8*8) (by intro i lo hi; simp (disch := omega) only [pair,capacity,schedule,if_pos,if_neg]; try (split_ifs <;> rfl))]

/-- The nonroot comparison allowance `P′`: the internal frames below the root. -/
theorem nonroot_squares (l : Layer) :
    ∑ i ∈ Finset.Ico 2 (count l / 2), pair l i = squares l - capacity l 2 ^ 2 := by
  have e := square_sum l
  have c : count l / 2 ≥ 2 := by cases l <;> decide
  rw [split _ (b := 2) (by omega) c,Finset.sum_Ico_succ_top (by omega),Finset.Ico_self,
    Finset.sum_empty,Nat.zero_add] at e
  have : pair l 1 = capacity l 2 ^ 2 := by
    rw [pair,← twin_cap l 1]; ring
  omega

end Alias29.U2752.LogHeap.Schedule
