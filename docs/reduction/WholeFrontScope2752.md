# Reconciling front pricing with the full proof inventory

At `3ebc9588313a461fe839d02c28a575bafeb3e74a`, follow the source
headers from Uniform2752RetainedFrontBound. The 163 modules total
17271817 bytes. Check the 155 exclusive names, Git blob identities
and raw lengths against the census writer's front.tsv. Use
scripts/WholeFrontScope2752.py with that file as its sole argument
under python3 -I -B. Input SHA256
`363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88`.

| Family | Modules | Raw B | Exclusive layout B |
|---|---:|---:|---:|
| RetainedFront | 55 | 2362983 | 2318395 |
| SieveBinsData | 34 | 5006058 | 4997844 |
| SieveColData | 17 | 4246064 | 4240154 |
| SieveSetsData | 6 | 2808004 | 2804824 |
| SieveShortData | 1 | 974884 | 888913 |
| SieveColGroups | 1 | 675030 | 674911 |
| Other exclusive sieve | 41 | 1134852 | 1101121 |
| Exclusive total | 155 | 17207875 | 17026162 |
| Already shared | 8 | 63942 | — |

The 2.3 MB incremental estimate in step 3.6.1.1.3 describes the
first line. If that line alone was booked, carry another 14707767
layout bytes in this inventory. If the exclusive total is already
charged, add nothing. Count the other eight once where shared.

## Why the deeper headers matter

The main table for each of twenty rates and its extra lookup appear
in HBr. The proof calls the corresponding HRef_le. For example the
main walk uses binsD_good and bins_of_good in RetainedFrontWalk
lines 433–445, with concrete shape checks in RetainedFrontGaps.
The extra proof in RetainedFrontExtraR30 from line 96 invokes
extra0_le and the other populated columns. InteriorBandSieveBoundAll
lines 69–72 use pieces_cover with ChOf, gP and gL. For an empty
column RetainedFrontExtra line 178 still uses pieces_cover. See
RetainedFrontSieve2752 and InteriorLoadBound2752 for the interfaces.

These examples refute treating both headers as unused imports.
They do not establish necessity of every individual byte. The
20-rate shared walk at a6435d803 is a proposed alternative.
The case check at 33f612f59 verifies outputs in Python. Neither
supplies a validated smaller closure here. Credit a cut only after
identifying the replacement proof, recomputing reachability from
all roots and checking the resulting consumers through the queue.
