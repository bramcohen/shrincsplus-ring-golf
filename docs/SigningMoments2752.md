# Per-key compression moments at 2,752 bytes

[CompressionBudgets](../src/ShrincsGolf/Statements.lean) uses one
inequality **for each secret key** and each of keygen and signing.
For block budget B and the honest charge N it requires

```
E[2^(16 N / B)] ≤ 2^16
```

The message is uniform and the three programs share a random oracle.
An unreached signer costs zero blocks, which contributes **one** to
the expectation. A failed signer contributes its entire charge.
Verification cannot alter that charge.

## Exact Lean reduction

[SignAdaptiveMoment.lean](../src/SignAdaptiveMoment.lean) proves
`Alias29.U2752.images2752_compressionBudgets_iff` for the concrete images.
Its right side consists of two real-valued bounds at each key.

* Keygen starts with an empty cache. Run the [adaptive
  price](../src/KeygenAdaptiveMoment.lean) with rate `2^(16 / 395263)`
  and terminal weight one.
* For signing, average `Submission.signPrice` over messages. This time
  keygen runs at rate one and fills the cache. If it returns a public
  key, start the signing price with that cache, rate `2^(16 / 3744996)`
  and terminal weight one. A failed keygen returns weight one directly.

At a new query the recurrence averages over all 256-bit replies.
A repeated query reuses its recorded reply. Each query multiplies the
price by the current rate raised to the number of blocks, including
repeats and multi-block queries. Therefore signing pays for rereading
a keygen query, with the very same answer. There is no independence
assumption between the programs.

`Adaptive.table_weight` allows a terminal payoff that reads a program's
result. `Adaptive.charge` moves a returned machine count into the recursion
for any incoming cache. `Submission.signPrice_eq` then removes verification
from the charge calculation in both branches of the signing result.
Neither equivalence assumes termination, total keygen or correct
signatures. **Both numerical upper bounds remain open.**

## Run the diagnostic

Build the [images and runner](Images2752.md#build-and-run) and check
the binary checksums. Use a runner built with `--oracle-seed` support.
The following sample uses the original signer from
[PR 183](https://github.com/bramcohen/shrincsplus-ring-golf/pull/183)
with code SHA-256
`cf580c42c0ea455fd8237de60e9f06c09fd54a77bd6968b8eec7d5d93da88900`.
An image change requires a new run.

```sh
lake build +SignAdaptiveMoment
python3 -B tools/measure_moments2752.py build/rv-run build/images2752 \
  --seed 9592915aba10492c9f6b85ddf7899b42a5fbdd463c890fa578e50a68baee9e9b \
  --count 512 --jobs 4 --jsonl build/moments.jsonl
```

The [sampler](../tools/measure_moments2752.py) uses four public keys.
`sequence` is 00 through 1f, `zero` is 32 zero bytes, `ones` is 32 ff
bytes and `digest` is key 1 of the [original fixture
series](../tools/check_images2752.py). Use `--key sequence` to restrict
the run. The count is per key. Omitting `--seed` generates a new public
seed. The JSONL path must be new and receives one row per trial.

Each key and trial number determines two separate pseudorandom draws
from the public seed, one message and one oracle seed. Keygen, signing
and verification use the same [seeded test function](Images2752.md#choosing-a-test-oracle)
within a trial. This reproduces repeated answers without storing a query
table. Pass `--fixed-oracle` for a separate diagnostic with plain SHA-256
on the same messages. Neither mode samples the full random-oracle law.
A guest failure keeps its cost. A host error or a run hitting the cycle
or step cutoff aborts the experiment.

## Measurements on the original signer

For each program, the exponential equivalent is the number of blocks
`(B / 16) log2(mean(2^(16 N / B)))`. The script subtracts the maximum
count before exponentiating, then adds it back to this equivalent.
The comparison points are 395,263 blocks for keygen and 3,744,996 for
signing. A positive difference indicates an excess in this sample.

All 2,048 signatures verified. Each row uses 512 trials. Compare the
moment column with 65,536. The standard errors are in blocks.

| Key | Program | Mean blocks | Moment | Equivalent blocks | Difference | Std. error | Largest share |
|---|---|---:|---:|---:|---:|---:|---:|
| sequence | keygen | 394,785.4 | 64,733.8 | 394,824.0 | -439.0 | 73.3 | 0.22% |
| sequence | sign | 3,722,536.8 | 68,601.7 | 3,760,434.0 | +15,438.0 | 8,946.4 | 1.28% |
| zero | keygen | 394,841.0 | 64,833.6 | 394,878.9 | -384.1 | 72.9 | 0.23% |
| zero | sign | 3,709,077.9 | 64,243.9 | 3,738,271.8 | -6,724.2 | 7,376.8 | 1.01% |
| ones | keygen | 394,863.3 | 64,873.0 | 394,900.6 | -362.4 | 72.3 | 0.22% |
| ones | sign | 3,714,203.3 | 67,389.8 | 3,754,415.4 | +9,419.4 | 9,639.9 | 1.66% |
| digest | keygen | 394,671.7 | 64,527.9 | 394,710.5 | -552.5 | 73.6 | 0.23% |
| digest | sign | 3,716,390.8 | 66,556.3 | 3,750,212.5 | +5,216.5 | 8,135.3 | 1.15% |

The SHA-256 of the JSONL output in the default key order is
`4a650fb307132a30943d67492b7a65ba70702d131939c44cbf012cbc44d2b71c`.

The keygen estimates are 362 to 553 blocks below the parameter. For
signing, all four arithmetic means are below the parameter but three
exponential equivalents exceed it. Each signing difference lies within
two estimated standard errors of zero. This panel cannot resolve the
sign of a small excess or a small margin.

The standard error is a first-order estimate on the block scale. With
shifted exponential weights w and sample size n it is
`B / (16 ln 2) × stdev(w) / (sqrt(n) mean(w))`. The largest share
is `max(w) / sum(w)`. These diagnostics describe the variation in the
sample under an independent-draw approximation. They cannot account
for rare paths absent from the sample or validate a universal
random-oracle inequality.
