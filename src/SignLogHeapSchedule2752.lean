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

/-- The product of the two child capacities of frame `i`. -/
def pair (l : Layer) (i : ℕ) : ℕ := capacity l (2*i) * capacity l (2*i+1)

/- Shared interval certificates, as in ReaderCostSchedule2752.md. -/
private def Band (l : Layer) (a b x y : ℕ) : Prop :=
  (∑ j ∈ Finset.Ico (2*a) (2*b), capacity l j) = x ∧
  (∑ j ∈ Finset.Ico a b, pair l j) = y

private theorem constantBand (l : Layer) (a b v : ℕ)
    (same : ∀ j, 2*a ≤ j → j < 2*b → capacity l j = v) :
    Band l a b ((2*b - 2*a)*v) ((b-a)*(v*v)) := by
  refine ⟨flat _ _ _ _ same,flat _ _ _ _ ?_⟩
  intro i lo hi
  rw [pair,← twin_cap l i,same (2*i) (by omega) (by omega)]

private theorem joinBand {l : Layer} {a b c x y z w : ℕ}
    (left : Band l a b x y) (right : Band l b c z w) (lo : a ≤ b) (hi : b ≤ c) :
    Band l a c (x+z) (y+w) :=
  ⟨(split (capacity l) (a := 2*a) (b := 2*b) (c := 2*c) (by omega) (by omega)).trans
      (congrArg₂ Nat.add left.1 right.1),
    (split (pair l) lo hi).trans (congrArg₂ Nat.add left.2 right.2)⟩

set_option maxHeartbeats 3000000 in
private theorem ht2Bands : Band .ht2 1 512 (total .ht2) (squares .ht2) := by
  have h0 := constantBand .ht2 1 2 10988 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h1 := constantBand .ht2 2 4 2482 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h2 := constantBand .ht2 4 8 1237 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h3 := constantBand .ht2 8 16 458 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h4 := constantBand .ht2 16 32 293 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h5 := constantBand .ht2 32 64 135 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h6 := constantBand .ht2 64 128 105 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h7 := constantBand .ht2 128 256 64 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h8 := constantBand .ht2 256 512 8 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have s1 := joinBand h0 h1 (by decide) (by decide)
  have s2 := joinBand s1 h2 (by decide) (by decide)
  have s3 := joinBand s2 h3 (by decide) (by decide)
  have s4 := joinBand s3 h4 (by decide) (by decide)
  have s5 := joinBand s4 h5 (by decide) (by decide)
  have s6 := joinBand s5 h6 (by decide) (by decide)
  have s7 := joinBand s6 h7 (by decide) (by decide)
  have s8 := joinBand s7 h8 (by decide) (by decide)
  exact s8

set_option maxHeartbeats 3000000 in
private theorem ht1Bands : Band .ht1 1 992 (total .ht1) (squares .ht1) := by
  have h0 := constantBand .ht1 1 2 9270 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h1 := constantBand .ht1 2 4 2283 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h2 := constantBand .ht1 4 8 1185 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h3 := constantBand .ht1 8 16 627 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h4 := constantBand .ht1 16 32 344 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h5 := constantBand .ht1 32 64 140 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h6 := constantBand .ht1 64 124 81 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h7 := constantBand .ht1 124 128 81 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h8 := constantBand .ht1 128 248 69 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h9 := constantBand .ht1 248 496 9 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h10 := constantBand .ht1 496 992 3 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have s1 := joinBand h0 h1 (by decide) (by decide)
  have s2 := joinBand s1 h2 (by decide) (by decide)
  have s3 := joinBand s2 h3 (by decide) (by decide)
  have s4 := joinBand s3 h4 (by decide) (by decide)
  have s5 := joinBand s4 h5 (by decide) (by decide)
  have s6 := joinBand s5 h6 (by decide) (by decide)
  have s7 := joinBand s6 h7 (by decide) (by decide)
  have s8 := joinBand s7 h8 (by decide) (by decide)
  have s9 := joinBand s8 h9 (by decide) (by decide)
  have s10 := joinBand s9 h10 (by decide) (by decide)
  exact s10

set_option maxHeartbeats 3000000 in
private theorem ht0Bands : Band .ht0 1 512 (total .ht0) (squares .ht0) := by
  have h0 := constantBand .ht0 1 2 11800 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h1 := constantBand .ht0 2 4 2540 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h2 := constantBand .ht0 4 8 1214 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h3 := constantBand .ht0 8 16 448 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h4 := constantBand .ht0 16 32 293 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h5 := constantBand .ht0 32 64 129 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h6 := constantBand .ht0 64 128 74 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h7 := constantBand .ht0 128 256 64 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have h8 := constantBand .ht0 256 512 8 (by
    intro j lo hi
    simp (disch := omega) only [capacity, schedule, if_pos, if_neg])
  have s1 := joinBand h0 h1 (by decide) (by decide)
  have s2 := joinBand s1 h2 (by decide) (by decide)
  have s3 := joinBand s2 h3 (by decide) (by decide)
  have s4 := joinBand s3 h4 (by decide) (by decide)
  have s5 := joinBand s4 h5 (by decide) (by decide)
  have s6 := joinBand s5 h6 (by decide) (by decide)
  have s7 := joinBand s6 h7 (by decide) (by decide)
  have s8 := joinBand s7 h8 (by decide) (by decide)
  exact s8

theorem cap_sum (l : Layer) :
    ∑ j ∈ Finset.Ico 2 (count l), capacity l j = total l := by
  cases l with
  | ht2 => exact ht2Bands.1
  | ht1 => exact ht1Bands.1
  | ht0 => exact ht0Bands.1

theorem square_sum (l : Layer) :
    ∑ i ∈ Finset.Ico 1 (count l / 2), pair l i = squares l := by
  cases l with
  | ht2 => exact ht2Bands.2
  | ht1 => exact ht1Bands.2
  | ht0 => exact ht0Bands.2

#print axioms constantBand
#print axioms joinBand
#print axioms ht2Bands
#print axioms ht1Bands
#print axioms ht0Bands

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
