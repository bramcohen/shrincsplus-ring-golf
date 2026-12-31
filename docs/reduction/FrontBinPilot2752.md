# BinsData4 queue inputs

Contract and all-shard reference comparison at
5d3643e4972a1fd9d309c14a1f602788280cefc4 in FrontRowCheck2752.
Run `python3 -I -B docs/reduction/scripts/FrontBinPilot2752.py --out DIR`
with a fresh private directory outside this repository. Without --out
it just checks. Git must have ba77e73e238c6e12f276bce4e08786de37de61dc.
Each subdirectory contains Uniform2752InteriorBandSieveBinsData4.lean.
Use one version at a time in place of the identically named source
at that base. Generated inputs stay out of public git.

| Directory | Raw bytes | File SHA256 |
|---|---:|---|
| plain | 301448 | 0da31f9541023445fcbf9b406f84979a8f73e6e9c3995bacd6afd85e5cffb4fd |
| BF | 202914 | 2061add69910252aa18f5f6e9aac86541e3a66d9d77b3131d36452e03b6bcda4 |
| BP2 | 25392 | 9307f5dbb0d9cb995d25abf402add9d90168ed42c65787bb1b92acd04976992a |

Each replacement uses 84 distinct tags. The Python reader compares
the entire ordered result with the baseline, using the checked
baseline words for BP2. The Lean reader uses rowN. The tail beginning
with theorem good00 is unchanged. Check good00 through good22 and
rows_good with their axiom reports. Require fresh module timings
under the same queue configuration. Compare user plus system CPU,
real time and peak RSS separately, then repeat for an identical
downstream main-rate consumer. A cached baseline supplies no CPU
comparison. The raw file sizes include readers and original comments.
No extrapolated saving, successful elaboration or timing claimed.
