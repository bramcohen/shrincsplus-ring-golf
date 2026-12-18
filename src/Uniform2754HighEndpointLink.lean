/-
The modelling link, stated.  No proof is attempted here.

Everything on the D1 endpoint side is now proved or measured except one thing:
that the review's prices bound the *physical* cost.  This file fixes that gap as
named statements, so that it can be read, cited and attacked on its own.  Its
shape follows what the Lean ledger actually consumes.

THE LEDGER INTERFACE.  `poolFine` (Fine.lean) prices the late dates of each load
through its hypotheses `lateFine` and `late`, which ask, at every endpoint and
date, that `Forest.Physical.piece k n j m` be at most the endpoint price.
`piece` is `occurrenceCost (completeClass j (span j) _ m) k n`, the physical cost
of complete class `m`, and the endpoint price is `EndTable.endPrice w k n j m`,
the booked ticks over `2^20 · w` with `w` the Lean endpoint weight.
`EndpointPriced` is that requirement on the cells the endpoint tick table
prices: dates 26 to 32 in every class, and dates 33 to 35 only in classes 0 to
3.  The review caps the size at 6 above t = 33, so at t = 34..36 (Lean dates
33 to 35) classes 4 to 8 carry zero ticks in `EndTable`; their cost is booked
in the old ledger columns instead -- `oldLargeSizes` for sizes 7 to 10 and, on
my reading of the column name, `oldLargeGap` ("large and gap 34-40") for size
11 and up.  Those columns are booked per width and load, not per date and
class, so they cannot be dropped into `poolFine`'s per-`(j, m)` price as they
stand; the assembly has to split them or price those cells another way.  An
unrestricted `EndpointPriced` would demand zero physical cost there, which is
false: the old-column check prices them at 4.382237 microG.  It is also guarded
by `w ≠ 0`: at a zero-weight endpoint
`endPrice` divides by zero, which Lean reads as 0, so the unguarded form would
demand zero physical cost there.  Such endpoints contribute nothing to the bill
-- `programBy` multiplies every endpoint price by its weight -- so the ledger
can take any price there; there is one, width index 2 at load 77.

THE MODEL.  The review prices each cell on one of two branches,
`used = min(projected, ordered)`, and books `usedTicks = 1 + ceil(used · 1025 ·
1024)` ticks, so its claim per cell is that the branch it chose bounds the
weighted physical cost.  That splits the gap in two:

* `ProjectedSound`: on the cells priced projected (3,261 of them), the weighted
  physical cost is at most `reviewProjected`, the review's projected price.  It
  is written over `genCount`, the number of minimal zero-gap covers by the arcs
  of `arcIndices` with alias weights `arcWeight`, which `CoverWired.lean` proves
  equal to the marker table.  So this is the statement against
  `arcIndices`/`arcWeight` and `occurrenceCost`.  The moment row `M` is a
  parameter: the review's model takes it from `high_extend_mom.cpp`.  Because
  `reviewProjected` is monotone in `M`, instantiating `M` at the archived
  moments gives the whole projected gap; the intended proof route is through
  the true moments of the endpoint process and the measured fact that the
  archive bounds them.

* `OrderedSound`: on the cells priced ordered, the weighted physical cost is at
  most the review's ordered price `O`.  `O` is left abstract: its model,
  `EndReview.end` with the 79 x 79 `sig` and the `generators` sums, is not
  transcribed, and Bram's open question about the `2^js[-1]` factor is a
  question about exactly this term.  The booked ledger reproduces the published
  `O` without that factor.

`BookedCovers` is the arithmetic: the chosen branch's price is at most the
booked ticks over `2^20`.  For projected cells that is greimela-73's CH28 (the
3,261-cell Lean table) given the moments as data; for ordered cells it holds by
construction of `usedTicks` from the published `O`.

`LinkSuffices` records the intended composition: the three together give
`EndpointPriced`.  `linkSuffices` proves it, so the decomposition has no
missing hypothesis; `ProjectedSound` and `OrderedSound` remain unproved.

CONVENTIONS.  Lean date `j` is the review's `t - 1`, so `j = 26..35` is
`t = 27..36`.  Load `n` is the review's `q`.  Width index `k = 0, 1, 2` is width
`u = 16, 32, 64`.  Class `m : Fin 9` is size `m + 3`, and class 8 collects every
size from 11 up, which matches the review's size 11 collecting every
`c + k ≥ 11`.  The review's leaf factor `2q / 2^min(11, 46 - t)` is
`2n / 2^min(11, 45 - j)` here, and its `g(u,t)^k` is omitted because `g = 1`
exactly at every endpoint width and date.

No `sorry`.
-/
import Uniform2754HighEndpointRegroup
import Uniform2754HighEndpointTicks
import Uniform2754HighEndpointCoverWired
import Uniform2754HighSourceOrbitClasses

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link

open Finset
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill (completeClass)
open scoped Classical

noncomputable section

/-- The physical cost of complete class `m` at date `j`, width index `k`,
load `n`: `Forest.Physical.piece`, with `span j` written out so that this file
stays clear of the gap ledger. -/
def physCost (k : Fin 3) (n j : ℕ) (m : Fin 9) : ℚ :=
  occurrenceCost (completeClass j (min 11 (45 - j)) (min_le_left ..) m) k n

/-- **The ledger interface**: what `poolFine`'s `lateFine` and `late` need from
the endpoint pricing, at every endpoint of nonzero weight, on dates 26 to 35. -/
def EndpointPriced : Prop :=
  (∀ (k : Fin 3) e, AtBy fineDest k e → weightBy fineDest k e ≠ 0 →
      ∀ j, 26 ≤ j → j < 32 → ∀ m : Fin 9,
        physCost k (e+1) j m ≤ EndTable.endPrice (weightBy fineDest k e) k.val (e+1) j m.val) ∧
  (∀ (k : Fin 3) e, AtBy HighSource.dest k e → weightBy HighSource.dest k e ≠ 0 →
      ∀ j, 32 ≤ j → j < 36 → ∀ m : Fin 9, (j < 33 ∨ m.val ≤ 3) →
        physCost k (e+1) j m ≤ EndTable.endPrice (weightBy HighSource.dest k e) k.val (e+1) j m.val)

/-- The review's projected price of size `sz` at load `n` and date `j`, with
target `T` and moment row `M`, written over the arc-cover count. -/
def reviewProjected (T : ℚ) (M : ℕ → ℚ) (n j sz : ℕ) : ℚ :=
  T * ∑ c ∈ range 3, ∑ kk ∈ range (n + 1),
    if min 11 (c + kk) = sz then
      (Uniform2754.EndCoverWired.genCount c kk : ℚ) * M kk
        * ((2 * n : ℚ) / 2 ^ min 11 (45 - j))
        * (Uniform2754.EndMarker.markDouble c kk : ℚ) / 1024 ^ c
    else 0

/-- The endpoint cells the review prices, fine and coarse: `D` is `fineDest` on
dates 25 to 31 and `HighSource.dest` on 32 to 35, and at dates 33 to 35 only
classes 0 to 3. -/
def Cell (k : Fin 3) (e j : ℕ) (m : Fin 9) : Prop :=
  ((AtBy fineDest k e ∧ 25 ≤ j ∧ j < 32) ∨ (AtBy HighSource.dest k e ∧ 32 ≤ j ∧ j < 36))
    ∧ (j < 33 ∨ m.val ≤ 3)

/-- The Lean endpoint weight of a cell's grouping. -/
def cellWeight (k : Fin 3) (e j : ℕ) : ℚ :=
  if j < 32 then weightBy fineDest k e else weightBy HighSource.dest k e

/-- **The modelling link, projected route.**  `proj k n j m` selects the cells
the review prices projected; `T` is the review's target and `M` its moment row,
both per width index, load and date. -/
def ProjectedSound (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ (k : Fin 3) e j (m : Fin 9), Cell k e j m → proj k (e+1) j m →
    cellWeight k e j * physCost k (e+1) j m
      ≤ reviewProjected (T k (e+1) j) (M k (e+1) j) (e+1) j (m.val + 3)

/-- **The modelling link, ordered route.**  `O` is the review's ordered price,
left abstract (see the module docstring). -/
def OrderedSound (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ) : Prop :=
  ∀ (k : Fin 3) e j (m : Fin 9), Cell k e j m → ¬ proj k (e+1) j m →
    cellWeight k e j * physCost k (e+1) j m ≤ O k (e+1) j m

/-- **The arithmetic**: the chosen branch's price is inside the booked ticks.
For projected cells this is CH28 given the moments as data. -/
def BookedCovers (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ) : Prop :=
  ∀ (k : Fin 3) e j (m : Fin 9), Cell k e j m →
    (if proj k (e+1) j m then
        reviewProjected (T k (e+1) j) (M k (e+1) j) (e+1) j (m.val + 3)
      else O k (e+1) j m)
      ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2 ^ 20

/-- **The intended composition**: the two modelling links and the arithmetic
give the ledger interface.  Proved below as `linkSuffices`. -/
def LinkSuffices : Prop :=
  ∀ proj T M O, ProjectedSound proj T M → OrderedSound proj O →
    BookedCovers proj T M O → EndpointPriced

/-- Dividing out a positive weight: if `w · x` fits in `t` ticks, then `x` fits
in the endpoint price `t / (2^20 · w)`. -/
theorem le_endPrice_of_weighted {w x t : ℚ} (hw : 0 < w) (h : w * x ≤ t / 2 ^ 20) :
    x ≤ t / (2 ^ 20 * w) := by
  rw [le_div_iff₀ (by positivity)]
  have h' := (le_div_iff₀ (by positivity : (0:ℚ) < 2 ^ 20)).mp h
  calc x * (2 ^ 20 * w) = w * x * 2 ^ 20 := by ring
    _ ≤ t := h'

/-- **`LinkSuffices` holds.**  The decomposition has no missing hypothesis:
given the two modelling links and the arithmetic, the ledger interface follows
by dividing out the (nonzero, hence positive) endpoint weight. -/
theorem linkSuffices : LinkSuffices := by
  intro proj T M O hP hO hB
  have key : ∀ (k : Fin 3) e j (m : Fin 9), Cell k e j m →
      cellWeight k e j * physCost k (e+1) j m
        ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2 ^ 20 := by
    intro k e j m hc
    have hb := hB k e j m hc
    by_cases hp : proj k (e+1) j m
    · rw [if_pos hp] at hb
      exact (hP k e j m hc hp).trans hb
    · rw [if_neg hp] at hb
      exact (hO k e j m hc hp).trans hb
  refine ⟨fun k e hAt hw j h26 h32 m => ?_, fun k e hAt hw j h32 h36 m hr => ?_⟩
  · have h := key k e j m ⟨Or.inl ⟨hAt, by omega, h32⟩, Or.inl (by omega)⟩
    rw [show cellWeight k e j = weightBy fineDest k e by simp [cellWeight, h32]] at h
    unfold EndTable.endPrice
    exact le_endPrice_of_weighted (lt_of_le_of_ne (weightBy_nonneg _ _ _) (Ne.symm hw)) h
  · have h := key k e j m ⟨Or.inr ⟨hAt, h32, h36⟩, hr⟩
    rw [show cellWeight k e j = weightBy HighSource.dest k e by
      simp [cellWeight, show ¬ j < 32 by omega]] at h
    unfold EndTable.endPrice
    exact le_endPrice_of_weighted (lt_of_le_of_ne (weightBy_nonneg _ _ _) (Ne.symm hw)) h

#print axioms linkSuffices

end

end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
