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

The date caps 4061488538753716463236 and 1082865549382424873639 come from
the archived width-fold calculation. At the side multiplier 181303504 / 10²²
their sum costs 93268942.199581 ticks rounded up to six decimal places.
This comparison alone does not certify that the profile masses fit the caps.
