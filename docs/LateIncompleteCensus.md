# Late incomplete census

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
