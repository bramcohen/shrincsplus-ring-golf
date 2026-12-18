/-
The class-8 projected bound at the endpoint dates j = 26..32.

`classOf m = min 8 (m-3)`, so class 8 is not one size but every size from 11
up: `sizes n h 8` runs to `m = n + 2`, which at the endpoint loads means 80.
`shapeBound` stops at `m ≤ 30`, so the sharp template count is unavailable over
most of the class, and that -- not the pricing -- is what has kept class 8 out
of the endpoint certificates.

`Uniform2754HighEndpointProjected.lean` already removed the `n ≤ 28` hypothesis
by taking the template count as a parameter `SC` with a covering hypothesis
`count`.  This file supplies a `count` that holds at every size, so class 8 can
be priced at all seven dates with nothing left quantified over `m`.

The bound is `h ^ m`, assembled from three lemmas that were each already
present and none of which carries a size restriction: `templateCount` bounds
the templates by the enumeration `countAt`, `monotone` widens the branching
`min h (m-1)` to `h`, and `cap` bounds `count h m` by `h ^ m`.

**It is crude, and deliberately so.**  At `h = 11`, `m = 80` it is `11 ^ 80`.
Nothing here claims it gives a useful price; what it gives is the class-8
instance of `priceOn` with no hypothesis about `m`, so that the only thing
still missing for class 8 is a sharp count, which is a bounded arithmetic
problem rather than a structural one.

Why the sharp count stops at 30, concretely.  `packed h l r n` packs the counts
into base `radix = 2 ^ 112`, and `bounded` needs each digit to fit, which holds
because `count h m ≤ 11 ^ 30 < 2 ^ 104`.  Reaching larger sizes therefore needs
a larger radix and the packed table recomputed at it.  That is a constant
change and a recomputation, not a new argument.

Scope of that extension (not started; primary to decide).
* *Only `H11` is needed.*  Class 8 is priced at `h = spanAt j = min 11 (45-j)`,
  which is 11 for every `j ≤ 34`, so the endpoint dates 26 to 32 never use
  `H2`-`H10`.  Of the ten tables only `H10` and `H11` use the data/rows
  certificate route at all; the rest decide directly.
* *Size range.*  `sizes n 11 8 = Icc 11 (n+2)` and endpoint loads run to
  `n = 77`, so sizes reach 79.  A cap of 80 (`packed 11 (-1) 0 80`, sizes 0 to
  79) suffices.
* *Radix.*  `bounded` needs `count 11 m < radix` for `m ≤ 79`, and `cap` gives
  `count 11 m ≤ 11 ^ 79 < 2 ^ 274`.  Taking `radix = 2 ^ 280` keeps limbs on hex
  boundaries, as the current table's literal does.  `bounded`, `low`,
  `decode` and `general` restate with 79/80 in place of 30/31 and need nothing
  new.
* *Cost.*  The certificate's state set, 6120 entries for `h = 11`, does not
  depend on the cap, so the number of row checks is unchanged.  Each packed
  value grows from `31 · 112 = 3472` bits to `80 · 280 = 22400` bits, about
  6.5x.  `H11Data` is 5,470,872 bytes now, so roughly 35 MB after, and since
  the row checks are bignum additions and shifts by the radix, check time
  should scale near that 6.5x as well.  That puts it outside this 15 GiB
  container and plausibly inside the 128 GiB host.
* *Payoff.*  With it, `shapeBound 11 m` holds for `m ≤ 79` and `crudeCovers`
  can be replaced by the sharp count over the whole of class 8 at the
  endpoint dates.

What is now left for class 8, precisely.  `classEightPrice` discharges the
`count` hypothesis and the three side conditions; the remaining hypotheses are
the prefix cover `s`, `v`, `cover` and the mass bound `upper`, which are the
same inputs every other class needs and are not specific to class 8.  So class
8 is no longer blocked on anything of its own apart from the sharpness of the
count.

No `sorry`.
-/
import Uniform2754HighEndpointProjected
import Uniform2754OutsideTripleEdgeCounts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount

open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge (templateCount)
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical

noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

namespace EndClassEight

/-- The template count at every size, with no `m ≤ 30`.  `templateCount` is the
D2B worker's lemma in `Uniform2754OutsideTripleEdgeCounts.lean`; it is imported
rather than restated so there is one copy. -/
theorem crudeCount (h m : ℕ) : (templates h m).card ≤ h ^ m :=
  (templateCount h m).trans
    ((monotone 0 h (min h (m - 1)) m (-1) 0 (min_le_left ..)).trans (cap h m (-1) 0))

/-- Hence the covering hypothesis `priceOn` asks for, at any class and any
load. -/
theorem crudeCovers (n h : ℕ) (c : Fin 9) :
    ∀ m ∈ sizes n h c, (templates h m).card ≤ (fun h m => h ^ m) h m :=
  fun m _ => crudeCount h m

end EndClassEight

namespace Full
open Return.OrbitBill
variable {I : Type}

/-- **The class-8 endpoint price.**  At every date `j = 26..32`, with the span
`h = spanAt j` that `spanFits` certifies, the actual occurrence cost of the
whole of class 8 is bounded by the projected bill, with no hypothesis on the
sizes and none on the load.  The three side conditions of `priceOn` come from
`spanFits`, and the covering hypothesis from `crudeCovers`. -/
theorem classEightPrice {k : Fin 3} {n j : ℕ}
    (lo : 26 ≤ j) (hi : j ≤ 32)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j (spanAt j) (spanFits lo (by omega)).2.1 8) k n
      ≤ wideBillOn (fun h m => h ^ m) n j (spanAt j) 8 M :=
  priceOn (fun h m => h ^ m) (by omega) (spanFits lo (by omega)).1
    (spanFits lo (by omega)).2.1 (spanFits lo (by omega)).2.2 8
    (EndClassEight.crudeCovers n _ 8) s v cover M upper nn

/-- The same statement over the whole endpoint range.  `j ≤ 32` in
`classEightPrice` is the task's scope, not a limit of the argument: `spanFits`
asks only for `j < 44`, so the identical proof covers every endpoint date.  It
is recorded separately rather than by widening the bound above, so that the
scope primary asked for stays citable on its own. -/
theorem classEightPriceWide {k : Fin 3} {n j : ℕ}
    (lo : 26 ≤ j) (hi : j < 44)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, prior k j x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j (spanAt j) (spanFits lo hi).2.1 8) k n
      ≤ wideBillOn (fun h m => h ^ m) n j (spanAt j) 8 M :=
  priceOn (fun h m => h ^ m) (by omega) (spanFits lo hi).1
    (spanFits lo hi).2.1 (spanFits lo hi).2.2 8
    (EndClassEight.crudeCovers n _ 8) s v cover M upper nn

end Full

#print axioms EndClassEight.crudeCount
#print axioms EndClassEight.crudeCovers
#print axioms Full.classEightPrice
#print axioms Full.classEightPriceWide

end

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
