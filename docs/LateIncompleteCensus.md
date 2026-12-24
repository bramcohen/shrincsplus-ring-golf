# Late incomplete census

This note gives the commands that replay the side prices of the late incomplete rows (the 28 generated modules between `Uniform2753SidesData` and `Uniform2753Sides`, checked against `late_sides.sha256`), how the mapped packet prices come from `Uniform2754LateProductData`, and the daily sums for dates 32 and 33 against the 384789314-tick allowance. What "the census" in the title refers to is not stated in the original note.

**Target.** This note concerns checklist item 2.1.1 `late`, sub-item "incomplete piece, series route", which the 2,753 line and the 2,752 candidate both keep ([CHECKLIST.md](CHECKLIST.md), item 2.1.1). "Late incomplete" is that incomplete piece of `late`, with its target of 384,789,314 ticks (docs/SKELETON.md:745-746; `weightedIncomplete_of_series` in `src/Uniform2754LateIncompleteSeries.lean`); the checklist does not tie it to item 2.1.5 `incomplete`. Terms: [docs/GLOSSARY.md](GLOSSARY.md).

## Replaying the side prices

From the repository root, run the following commands in a fresh output directory.

```sh
root=$(pwd)
out=$(mktemp -d)
(
  cd "$out" || exit 1
  python3 -B "$root/generators/Uniform2753SidesGen.py" &&
    shasum -a 256 -c "$root/docs/late_sides.sha256"
)
```

Build the 28 generated Lean modules after `Uniform2753SidesData` and before
`Uniform2753Sides`. The generator has no external inputs. The hashes cover the
Lean sources. The kernel checks the slices and price numerators in those sources.

## Mapped packet prices

The degree multipliers and root price numerators come from
`Uniform2754LateProductData`. For load `n`, width `u`, date `32+c` and
degree `d`, the multiplier is `V n u c d / 65536`. The integer page
uses scale 2¹⁷⁶ so that the root calculation at scale 2¹⁹² absorbs
this denominator. `PacketCounts.mappedStart` proves the conversion.
`Rows.factorPositive` checks the multipliers for all active degrees.

`PacketCounts.RootBound` asks for a bound on the normalized root charge
at the mapped tariff. The numerator includes one extra unit for rounding.
Given this bound, `Rows.amountPaid` uses the packet quote to cover each
boundary directly. The current premium applies when the mask is nonempty.
The alternative `Rows.incomplete_of_envelopes` uses a different indicator,
so the mapped prices alone do not establish its two `OpenEnvelope` hypotheses.

## Daily sums

`Rows.mappedCap` checks the weighted sums over all widths and loads at
each of the 29 degrees. The maximum for date 32 occurs at degree 8 and
the maximum for date 33 at degree 10. Rounding up yields the respective
caps 17845658294766164182863 and 3377831883234823697443. The kernel also
checks that reducing either cap by one fails at the stated degree in
`Rows.capTight`.

`Rows.weightedIncomplete_of_root` combines these bounds with the checked
side multiplier 181303504 / 10²². The two dates cost at most
384789313.638117 ticks rounded up to six decimal places, leaving more
than 0.361883 ticks below the 384789314 allowance.
