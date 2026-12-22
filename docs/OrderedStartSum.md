# Pooled ordered starts

The comparison is for the sum over the winning cells. A cell may cost
more than its own allocation. The roster contains 5,716 cells with
376,943,650 ticks in total. One tick is 2^−20 μG.

**Conditional checkpoint.** The manifest pins the forecast replay and
provisional omissions. The forecast uses a floating prefix, with the first
five available directed omission entries substituted in the loss file.
The conditional theorem saves 76,035,747 ticks assuming the stated
premises. The final directed inputs and physical proofs are pending.

## Reproduction

The public branch includes the tick and schedule generators and their
CSV inputs. The forecast and rounded archive replay scripts are on the
private `bramcohen/w3-ordered` branch at
`917b631d92cef435850c83400e21918cb8e2be96`, under
`uniform2754/w3-ordered`. Follow its `certificate/README.md` to create
the replay and archive directories. The staging script verifies their
hashes before generating Lean inputs in a fresh directory outside src.

```sh
nice bash generators/ordered_start_stage.sh "$replay" "$archive" "$out"
```

For the import audit, include the resulting Lean files in the generated
source staging set. The public branch tracks the scripts and reproducible
inputs. The generated modules and intermediate replay artifacts stay in
the staging directories.

The roster uses rows with via equal to ordered. The integer stream gives
one nonnegative U and V per line, separated by whitespace. Zero products
can be left out of the stream provided the physical comparison accounts
for those terms. The loss file has columns k, n, loss_num. It supplies
one numerator in units of 2^−256 for each width index 0, 1, 2 and load
29 through 53 before multiplying by the load weight and cap.

With the generated files on the Lean import path, check the modules
below in order. Each name has prefix `Uniform2754OrderedStart`.
The generated modules are Roster, Loss and Bucket.

```
Overflow OverflowTotals Cap Roster Pooled Loss Omissions
Directed Fold Bucket Receipt Terminal
```

Before checking Terminal, build `Uniform2754ChainRepairRoundLastEight`
from the rounded archive and add its output to the import path.
See the [rounding replay instructions](../generators/rounded/README.md).

## What the proofs establish

* `pooled` separates overflow from the physical bill. Counting across
  disjoint cells first gives one charge per width and load. The dates are
  12, 16, 20, 24 and 28. `liveCap` handles earlier aligned dates by
  inclusion at date 12. Overflow takes at most 119 ticks under Terminal12.
* `checkedTerminal` supplies Terminal12 for every listed width and load.
  It extends the certified 77-helper bound to those loads using
  monotonicity in population and invariance in width.
* `decompose` reduces the ordinary comparison to one retained cover
  and one bound for dropped states per width and load. The removed mass
  can be bounded before the winning cell is known. The weighted sum of
  the supplied omission numerators costs at most 3 ticks.
* For degree f the prefix upper bound is U / (2^160 × 64^f).
  The suffix upper bound is V × 64^f / 2^100, including the outer
  price and cap. The scales cancel. For each positive U take the
  shift s = max(0, floor(log₂ U) − 11). The index j = floor((U−1)/2^s)
  lies below 4096. Charging (j+1) × 2^s rounds U up. Bucket j accumulates
  2^s × V and the kernel checks the resulting integer dot product.
* `pooledSaving` states the conditional comparison. Its named arguments
  expose the ordinary decomposition, upper bounds on both factors,
  nonnegativity of the suffix, bucket agreement, Terminal12 and the
  loss bound. `decompose` permits using the generated omission fee
  as the loss and reflexivity for the last argument.

## Remaining physical checks

The input digests identify a replay. They do not prove that it covers
physical events. The retained cover, bounds on the mass of dropped
states, prefix and suffix inequalities including the rolling table
comparison, and agreement between grouped physical terms and supplied
bucket sums must still be established before claiming the saving.
