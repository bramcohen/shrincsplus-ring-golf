# Lean check of the 2,753 count screen

Sub-document of [SKELETON.md](SKELETON.md) (hypertree count screen) and [CHECKLIST.md](CHECKLIST.md) item 1.3a. Contributed in pull request 57, merged 25 December after an isolated build (5 modules, 0 failures, standard axioms).

The project's target is 2,752 bytes. This page records a result stated for the 2,753 layout; what carries to 2,752 is the method (the predicate, the inclusion-exclusion count and the stage bound), which has to be re-run at the candidate's layer sums.

**Lean check of the 2,753 count screen (25 December, checklist 1.3a).** The five
modules under `Uniform2753.CountScreen` build with `lake build +Uniform2753ScreenDraw`.
[The predicate](../src/Uniform2753CountScreen.lean) uses the parameters in
[the frozen design](archive/Uniform2753Frozen.md) and the [three-tier schedule](https://github.com/Layr-Labs/shrincs.golf/blob/7f158394/submission/ShrincsGolfCandidate/S54F/Fold.lean#L32-L90).
HT3 starts its first chain at zero when the digit is 41. Its other digits need 42.
The new filter applies at selection time and leaves the rank space unchanged.

[The counting proof](../src/Uniform2753DigitCount.lean) uses inclusion-exclusion on
the required pairs. It encodes a word as a power of 2¹²⁸ with exponent equal to its
digit sum plus 1,200 times its start count. [The census](../src/Uniform2753ScreenCensus.lean)
checks that the sums are below 1,200 and that every coefficient fits in 128 bits.
The counts of all words and covering words match `newNX` and `newNS` in
`Uniform2753Bridge`. The table gives the number left after the additional screen.

| Layer | Screened words | Offer multiplier numerator over 10¹⁰ | Stage bound |
|---|---:|---:|---:|
| HT0 | 3276526144358588275813014649465837 | 11867760575 | 0.6578 × 2⁻¹⁹ |
| HT1 | 3127270784207558939199338161207618 | 11974504509 | 0.8241 × 2⁻²³ |
| HT2 | 3124360516055023266339040816760370 | 11976707271 | 0.8614 × 2⁻²⁸ |
| HT3 | 3141662660077027915844630148661146 | 11963683173 | 0.6735 × 2⁻³⁴ |

[The stage proof](../src/Uniform2753ScreenRates.lean) rounds up after each squaring.
The table gives upper bounds, so HT2 rounds up to 0.8614. [The draw proof](../src/Uniform2753ScreenDraw.lean)
counts 144-bit inputs for each carry under the `Uniform2753Bridge` thresholds.
It uses a bijective unranking, independent uniform draws and the original shortage
allowance. The actual search, retry loop and full signing cost still need proofs.
