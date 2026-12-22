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

## Bound

`Uniform2753CensusMoment.censusMoment` supplies the population cover for each
gap from a bound on the profile masses. `Uniform2753SingleEnvelope` combines
the widths and loads before taking the maximum over the 29 degrees.
`Uniform2753Geometric` turns that maximum into a price for each gap.
`Uniform2753SideBudget.collapse` sums the gap prices using the checked side costs.

The proposed date caps 17845658294766164182863 and 3377831883234823697443
are the upward-rounded mapped census estimates for dates 32 and 33.
At the side multiplier 181303504 / 10²² their sum costs 384789313.638117
ticks rounded up to six decimal places. The packet calculation uses the
nonempty mask to decide whether the current premium applies. Use
`Rows.incomplete_of_days` with direct boundary prices for these estimates.

`Rows.incomplete_of_envelopes` is a conditional alternative. Its profile
uses a different indicator for the current premium. The packet prices
alone do not establish the two `OpenEnvelope` hypotheses.
