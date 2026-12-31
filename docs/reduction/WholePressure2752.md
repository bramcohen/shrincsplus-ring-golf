# Product peaks invalidate the historical memory screen

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| WPR | 2 high | astra-w20 | WholePeak2752 and WholePressure2752 | 0 | 0 | 0 credit |

Withdraw memory feasibility for WF, WPP and WPS until repriced.
WholeFresh extended the residual timing sample. I incorrectly
carried that sampling restriction into whole-graph memory screening.
In particular it omitted most Product observations. No pilot
member of B003, B009 or B032 occurs in the new sample.

## Input audit

Use WholePeak2752.py with WholePacked2752 arguments through
--pc, no optional stem, then a path PEAK. Scan completed jobs
timestamped before 20261231T035900, matching archived source
Git blobs, with timing, successful log and olean. Use original S
at cae8a714ff and WholeBundles objects elsewhere. Include
all retained names with matching source, even those already
timed or allocated separately. This checks source identity
only. Imports, build flags and machine pressure can differ.

At observation 746 completed jobs give 8258 matches, 3207
names. Take each log's largest peak and retain every repeat.
Among 2244 repeated names median range 7086080 B, 90th
percentile by index 130809856 B, maximum 1900642304 B.
Sort by name then peak, one space between fields, LF per name.
Freeze PEAK at SHA256
c8b860633c9b304e58c6a38ea37edcb52a29f21e7620539a8ab81c0149757fda.
Late completions can change the archive. Use this exact
digest for the replay. Run WholePressure2752.py like WholeSpan2752
with PEAK immediately before the output stem.

## Counterexamples

For member m take d(m) as the positive excess of its highest
matched peak over the larger of 7 GiB and the old observation.
Add the sum of d over each bundle to its old peak. This exactly
replaces the old excess term. PC has 588 matches with 330
increases totaling 837.755 GiB, residuals 2158 with 128
increases totaling 0.407 GiB, other 461 with 199 increases
totaling 173.137 GiB. These sums are across different processes.
They do not measure simultaneous RSS.

| Plan | Bundles above 20 GiB | Largest | Revised screen B |
|---|---:|---|---:|
| WPP378 | 13 | B252 | 148373311488 |
| WPS378 | 17 | B255 | 150090289152 |
| WPS379 | 17 | B255 | 150281809920 |
| WPS380 | 14 | B252 | 137666322432 |

Even without summing, WPS380 B269 groups ScalarCellsA and D.
D alone reached 16982622208 B, A 15502065664 B. Under the
weaker rule of taking the maximum of the old bundle charge and
any individual observation, D cannot run alongside a process
charged even 7 GiB. B also reached 15498100736 B.

For this weaker rule dispatch again. Force a bundle solo if
even the minimum partner peak would cross 20 GiB. Each such
bundle requires an idle worker for its duration. If U is their
partial work and T total work including the unplaced C56
seconds, wall is at least (T+U)/2 for these unchanged jobs.
All added jobs must retain at least the 7 GiB base, or stay
inside the existing bundles. Bounds below rounded down to
seconds. They assume charges throughout each job.

| Plan | TR14 partial wall | Flat partial wall | TR14 total lower | Flat total lower |
|---|---:|---:|---:|---:|
| WPP378 | 29872.85 | 25466.61 | 39299 | 35140 |
| WPS378 | 29361.00 | 25030.36 | 39295 | 35131 |
| WPS379 | 29247.49 | 24875.98 | 39308 | 35138 |
| WPS380 | 29017.82 | 24713.05 | 39279 | 35131 |

For the flat case this leaves the decision open. New PC code
may change peak and duration. Measure a heavy grouped job before
adopting either the additive or maximum rule.
