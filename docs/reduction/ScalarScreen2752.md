# Scalar parent memory failures in the bundle plans

Both unsplit parents fail the memory screen. The archived job
`20261230T171115-bramcohen-w11-reader-land-r` on
bramcohen/w11-reader-land at 007627568de8f73a1edaee3047a7285ac1124c49
reports interpreter memory exceptions under `lean -M 16000`.
Both processes exited abnormally with return code −6 and neither
produced its olean. Each queued source has the same Git blob as
the file under src at that revision.

| Uniform2752FinalPProduct module | Wall s | User s | System s | RSS at failure, peak B |
|---|---:|---:|---:|---:|
| ScalarCellsC | 1772.99 | 1603.24 | 42.83 | 16784162816 |
| ScalarCellsE | 1540.92 | 1401.80 | 31.91 | 16777625600 |

The source blob IDs are 428dbc31aadd015b912c97339ceb924ae53d2cae
and 7941249fbbbe2e952de646177271e6176159e5ad respectively.
The corresponding log SHA-256 digests are
0760a022fae0b6aef88c6fede9da97d674226816f18603d77817ee0ff3de6b71
and ae864bf8ea0acbffd122fa79701aa8fa18a87cd04643cc0801f5126a6b18d480.

Keep both blocked until the W11 splits have successful measurements.
A roughly 16 GB Lean limit was insufficient in both runs. This is
a threshold on the process under that invocation. Neither a peak for a successful
run nor a measurement of the contest group follows. Serializing
a failing invocation still leaves it failing. Do not add these times
to the older capsplit3 observations or treat them as completed work.

## Locating the affected bundles

In the archived schedules, 21 of 93 put the two parent names in
the same bundle. This is a name index for rechecking the builds.
In the S projection used by BundlePlan2752, each parent name
already represents a 271 B module with eight direct cut imports.
Consequently the original failure cannot be assigned as a measured
peak of the projected wrapper. Conversely the estimated wrapper
cost cannot clear the original failure. Verify the actual source
and the transitive replacements before clearing a bundle.

The C cut numbers are 8, 11, 13, 16, 18, 21, 23, 26 and the E
numbers are 9, 12, 14, 17, 19, 22, 24, 27. Of these sixteen names,
54 schedules retain all sixteen and 39 omit both ProductScalar8_16Cuts2752
and ProductScalar9_32Cuts2752. Verify redirected consumers in the
latter case. Recompute the affected schedules after splitting,
including the import graph, launch count, checking work and peaks.
A passing replacement must cover the original intervals, check the
consumer, and fit the simultaneous group with its other jobs.

Run scripts/ScalarScreen2752.py with the frozen directory of schedule
TSVs. The script matches exact names in the last field. The input
digest 4cc9396346f278832821ac50bf2da788c80e8cd904ff661323c2af41f1ab59e6 covers each filename, a zero byte and the binary SHA-256
of its contents, concatenated in filename order. The table counts
cut names across each whole plan, independently of bundle location.

| Schedule | C | E | Cut names |
|---|---|---|---:|
| Big.190 | B159 | B160 | 14 |
| Big.196 | B163 | B164 | 14 |
| Big.197 | B164 | B165 | 14 |
| Big.202 | B168 | B169 | 14 |
| Big.207 | B172 | B173 | 14 |
| Big.211 | B176 | B177 | 14 |
| Big.216 | B179 | B180 | 14 |
| Big.219 | B183 | B184 | 14 |
| Big.226 | B188 | B189 | 14 |
| Big.229 | B189 | B190 | 14 |
| Big.232 | B197 | B198 | 14 |
| Big.234 | B199 | B200 | 14 |
| Big.240 | B204 | B205 | 14 |
| Big.242 | B201 | B202 | 14 |
| Big.252 | B213 | B214 | 14 |
| Big.263 | B212 | B213 | 14 |
| Big.266 | B215 | B216 | 14 |
| Big.270 | B219 | B220 | 14 |
| Big.277 | B225 | B226 | 14 |
| Big.283 | B237 | B238 | 14 |
| Fresh.364 | B268 | B268 | 16 |
| Fresh.384 | B282 | B282 | 16 |
| Fresh.416 | B304 | B304 | 16 |
| Frontier.189 | B158 | B159 | 14 |
| Frontier.190 | B159 | B160 | 14 |
| Frontier.207 | B172 | B173 | 14 |
| Frontier.240 | B204 | B205 | 14 |
| Frontier.242 | B201 | B202 | 14 |
| Frontier.283 | B237 | B238 | 14 |
| Frontier.371 | B308 | B309 | 14 |
| Frontier.499 | B445 | B446 | 14 |
| Frontier.529 | B464 | B465 | 14 |
| Guard.377 | B271 | B269 | 16 |
| Guard.378 | B271 | B269 | 16 |
| Guard.379 | B271 | B269 | 16 |
| Guard.380 | B309 | B311 | 16 |
| Guard.381 | B272 | B274 | 16 |
| Guard.382 | B303 | B305 | 16 |
| Guard.383 | B309 | B311 | 16 |
| Guard.384 | B303 | B305 | 16 |
| Guard.385 | B303 | B305 | 16 |
| Guard.387 | B309 | B311 | 16 |
| LB.364 | B283 | B283 | 16 |
| LB.376 | B306 | B306 | 16 |
| LB.377 | B293 | B293 | 16 |
| LB.393 | B304 | B304 | 16 |
| Packed.374 | B265 | B265 | 16 |
| Packed.375 | B269 | B268 | 16 |
| Packed.376 | B272 | B274 | 16 |
| Packed.377 | B266 | B269 | 16 |
| Packed.378 | B273 | B270 | 16 |
| Packed.380 | B271 | B271 | 16 |
| Packed.381 | B272 | B272 | 16 |
| Packed.382 | B273 | B275 | 16 |
| Packed.383 | B274 | B274 | 16 |
| Packed.384 | B278 | B276 | 16 |
| Packed.385 | B277 | B277 | 16 |
| Packed.386 | B278 | B279 | 16 |
| Packed.387 | B277 | B277 | 16 |
| Packed.390 | B314 | B315 | 16 |
| Packed.392 | B314 | B315 | 16 |
| Packed.423 | B346 | B347 | 16 |
| Packed.430 | B359 | B361 | 16 |
| Packed.479 | B399 | B401 | 16 |
| Packed.481 | B406 | B407 | 16 |
| Packed.568 | B484 | B486 | 16 |
| Packed.580 | B494 | B496 | 16 |
| Packed.660 | B565 | B566 | 16 |
| Packed.661 | B566 | B568 | 16 |
| Packed.662 | B567 | B569 | 16 |
| Proj.373 | B265 | B265 | 16 |
| Proj.381 | B272 | B272 | 16 |
| Serial.283 | B237 | B238 | 14 |
| Serial.371 | B308 | B309 | 14 |
| Serial.499 | B445 | B446 | 14 |
| Serial.529 | B464 | B465 | 14 |
| Trim.670 | B553 | B554 | 14 |
| Trim.673 | B554 | B556 | 14 |
| Trim.675 | B559 | B556 | 14 |
| Trim.683 | B561 | B564 | 14 |
| Trim.699 | B576 | B577 | 14 |
| Trim.710 | B584 | B585 | 14 |
| WB.354 | B278 | B278 | 16 |
| WB.360 | B282 | B282 | 16 |
| WB.366 | B288 | B288 | 16 |
| WB.373 | B292 | B292 | 16 |
| WB.376 | B296 | B296 | 16 |
| WB.378 | B299 | B299 | 16 |
| WPP.378 | B271 | B269 | 16 |
| WPP.384 | B278 | B276 | 16 |
| WPS.378 | B271 | B269 | 16 |
| WPS.379 | B271 | B269 | 16 |
| WPS.380 | B268 | B270 | 16 |
