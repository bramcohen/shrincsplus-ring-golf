# Warm endpoint menus

From the repository root, run

```sh
python3 -B generators/Uniform2754WarmMenus.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/SHA256SUMS)
```

Use the ten outputs as Lean sources when building the warm loads. Keep
them outside Git. The module templates contain the proof interfaces. The
only numerical input file is `src/Uniform2754OrdinaryGapLimits.lean`.

Load 5 uses a 160-bit replay, with one extra part in 65536 for rounding.
The tight rear menu leaves the fresh-ticket factor outside its coefficient.
Loads 8 and 9 use rounded integer steps and pack each upper bound in a
40-bit slot with a 28-bit mantissa and the exponent starting at bit 29.
The mask prices convolve the decoded bounds before a second upward rounding.
The generator proposes witnesses. Lean checks the menu and price inequalities.

The same command includes the load-10 and load-11 menus. To rebuild
the cohort inputs for loads 8 through 11, also run

```sh
python3 -B generators/Uniform2754WarmStreams.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/STREAMS.sha256)
python3 -B generators/Uniform2754WarmCohorts.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/COHORTS.sha256)
```

The three integer weights per load in `data/Uniform2754WarmWidths.csv`
are proposals. TraceLagWidth independently normalizes the rational
weights using their greatest common divisor. The cohort identities and
the connection to the width basis are checked in Lean.

The menu command also generates SixMenus and SevenMenus. Both use the
tight scaling of the fresh term. Load 7 only includes front degrees
that fit alongside the incoming count, as required by its menu check.

Generate the checks for the two small-load witnesses using

```sh
python3 -B generators/Uniform2754WarmSmall.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/SMALL.sha256)
```

This emits both wide schedules, front and rear checks, mask-price checks,
cash equations and the final loads. The Lean modules compute the frozen
invoices from each mask's cost function. The last two checks compare
the resulting prices with the proposed load ceilings.

For the full tail, run the following after the small-load commands.

```sh
python3 -B generators/Uniform2754WarmCohorts.py --tail .build/warm
python3 -B generators/Uniform2754WarmSmall.py --tail .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/TAIL.sha256)
```

WarmStreams checks the three threshold pairs at load 8 against the
tracked setup and generates the streams for loads 9–28. Generate the
streams before checking any of these loads, including the smaller ones.
The four shared books check the two evaluations of each debt row at
1 and 2^1024. The first stage uses its width-specific book and the
later stages share Book16B7. Each book also checks its matrix coefficient
bounds for all supported row indices through load 28. At each load, a
separate BulkMatrix module checks the weighted rows of Book16B7 once.
All three widths and all five later stages reuse that matrix.
Book16B7 also proposes the common fee rows through g = 9. Lean
compares every offset and multiplier to the defining matrix before
reusing a row. Root rows and larger g still use the defining matrix.

Each of the six stages checks the proposed fee table against packed
diagonal samples. Groups of eight consecutive diagonals share age
calculations during kernel reduction. Each diagonal holds up to 110
samples of 256 bits. Pairs share a shift and a combined size check.
On diagonal r, band s reads g = r − s. The matrix can skip bands
below r at the root and below r − 9 after stage one. The proof
checks the offset alignment and shows that each omitted lane is zero.
The initial age sum has just one term because c = 0 at the root.
An oversized sample forces the word to at least
2^28160, so the size test and the dot products share the same packing.
After the root stage, the previous gross check certifies the packed
digit cutoff used to compute the next age sums. Four complete pairs
of age contributions are evaluated together, with the original sum
used for the remaining terms.

Each stage sums the two arms of the clipped fee words to
verify gross amounts directly on the checked portion of the cache.
The rank check fills inactive entries with zero. Lean verifies that the
gross sums read only active cells, so they can use the proposed words
directly. At stage zero only g = 0 can contribute.
Later stages require i ≤ 9, and from stage two they also require g ≤ 9.
Each stage checks all debt entries against the two packed projections.
One StreamsQ module per load checks all six stages at each of the three
widths and exports the original state and debt equalities in separate
namespaces. The frames and the load-10 light sweeps import these
modules directly. Load 8 keeps its original direct verification.

The tail command uses the shared mask fee for loads 12–28. It reads the
ceilings from `proposal` in `src/Uniform2754ChainWarmProofWarmTail.lean`.
The proof target is `Uniform2754ChainWarmProofCompleteWarm`. Generating
and hashing the files does not check the load inequalities. They require
building the Lean modules with all upstream tables available.

## Rank books and root prices

```sh
python3 -B generators/Uniform2754WarmBooks.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/Books.sha256)
```

The generator uses the four-coordinate alphabet in `src/Alias29Alphabet.lean`.
It counts ranks by prefix sums, groups identical rows in first-occurrence
order and packs their frequencies into 11-bit slots. For each root load
through 28 it computes the alternating sum over masks and rounds upward
at scale 2^500. The root template checks every limb against the catalogue.

## Pooled loads 3 and 4

```sh
python3 -B generators/Uniform2754WarmPooled.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/Pooled.sha256)
```

The menu generator rounds the load-3 and load-4 coefficients up to
powers of two. The pooled generator uses the existing load-3 panel.
For load 4 it evaluates the two menus against the last rank catalogue
using the twelve entries of `data/Uniform2754WarmMoments.txt`. These
are the degree-at-most-four entries with first index at most two from
the exact height-78 replay, in the order (first index, degree, numerator).
The common denominator before taking differences is (1020 × 32400²)^79.

Both ledgers use the maximum of the four starting costs and seven
successive fallback steps, rounding each result up to a multiple of
2^(-360). The first five steps share their prices across widths.
The load-4 rate module packs prices at scale 2^500 into 512-bit limbs.

## Rank catalogue modules

```sh
python3 -B generators/Uniform2754ChainRimHistGen.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/Hist.sha256)
```

This writes the two top catalogues and the 36 groups of slots imported by
the nine existing `Uniform2754ChainRimHistU*` index modules. The histogram
and book generators share the rank calculation from `src/Alias29Alphabet.lean`.
The emitted Lean proofs check the original sequence in slices of up to
80 entries and verify the packed frequency counts separately.

## Degree-28 signed replay

Run this command with Python 3.10+, NumPy, a C++17 compiler and GMP
including its C++ bindings. On Homebrew add `--gmp "$(brew --prefix gmp)"`
if the compiler cannot find the headers or libraries.

```sh
python3 -B generators/Uniform2754WarmReplay.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/Replay.sha256)
```

The Python stage reads the guard ranks, enumerates the signed four-slot
trees, groups identical rank tuples and computes the guard moments.
The single-threaded C++ stage packs the three exponential generating
series for rank, shift and input moments with common factorial 28!.
It uses stride 29 and extracts the central coefficient at offset 28.
The eight midpoint tables use the index j(j+1)/2+i for sorted cuts
(i,j), leaving slots (2,2) and (3,3) empty.

The generated grid supplies candidate values only. The digit certificate
command below also generates the proofs for the two contractions.
`Uniform2754WarmReplayChecked` connects them to the original numerator
used by `Uniform2754ChainRimAccepted`. The separate
`Uniform2754WarmReplayDigit` lemmas establish bounds and uniqueness for
a signed coefficient and show why the central indices coincide.

### Guard certificates for the midpoint calculation

Run `python3 -B generators/Uniform2754WarmGuards.py OUTPUT` with NumPy
installed. Compare stdout with `generators/warm/Guards.sha256`.
The generator uses the rank weights from `Uniform2754RimArithmeticGuard`
to pack the 16 mask counts per rank in base 1024. It checks all 79 centered
moments against the independent guard count in `Uniform2754WarmReplay.py`.
The generated modules check the packed rows against the Lean definitions.
For the six ordered cuts with coordinates at most two, the generator
also emits the nonzero signed rank counts and the moment pages. Each
moment occupies a 464-bit field. The largest value uses 438 bits.
The proof for reversed cuts uses symmetry of the guard moments.

### Signed support

Run `python3 -B generators/Uniform2754WarmRoutes.py OUTPUT` with NumPy
installed and compare stdout with `generators/warm/Routes.sha256`.
The generator pairs consecutive signed slots, joins the two early pairs
at matching cuts and groups the 456 jobs by their 184 rank patterns.
It computes each proposed endpoint list separately from the four-slot
recurrence. The generated Lean modules verify the pair banks, job order
and signed endpoint expansions. The same four pair banks supply
the eight late supports starting at the active midpoint cuts. The
`warmEdges%` elaborator builds compact endpoint literals. Lean checks
their expansions together against the recurrence.

`Uniform2754WarmReplayMidpoint.middleReplay` reduces the midpoint
premise to signed digit checks on those eight supports. Its proof
bounds the total absolute weight by 2^18 and uses 1280-bit fields
after dividing out the common guard factor 1020^50. The early check uses
the certified midpoint values as its input.

`Uniform2754WarmReplayCache` proposes literal values for the six input
series and the first 34 shift series. Lean checks these values against
the definitions and proves that the cached message agrees with the
original fast message for every group. Outside the checked ranges the
cache delegates to the original definitions.

### Exact signed digit certificates

With the same dependencies as the replay generator, run

```sh
python3 -B generators/Uniform2754WarmDigits.py .build/warm
(cd .build/warm && shasum -a 256 -c ../../generators/warm/Digits.sha256)
```

Use `--gmp "$(brew --prefix gmp)"` when needed. This includes the replay
grid and reproduces its original hash. Keep the generated Lean files
outside Git. Generate the guard and support modules first for the build.

The four Profiles modules check the 16 possible selection masks. Each
profile stores two counts and three features per slot. Equal profiles
can be merged because this preserves every weighted sum. The batch
modules select the features for each pattern. They check the resulting
straight-line expressions by reflexivity and the cached signed messages
against their defining sums. The mask and score fields use 20 bits each.
The largest projected component or weight is 228825, which uses 18 bits.

The generator partitions patterns in increasing code order, using seven
early and 39 late batches. The C++ program supplies residues modulo
`(2^w)^(29*(29-c))` for each batch, source cut and column. The field
width w is 2048 for the early stage and 1280 for the late stage. The
Cert modules recompute those residues with the Lean kernel. The Join
modules combine them by modular addition, identify the concatenated
routes with the original supports and check each signed digit against
the replay grid. The only files passed from C++ to Lean are the proposed
values embedded in the generated modules.

### Packed input modules for the warm proofs

The proof sources use the canonical grouped stream modules. The
per-width modules for loads 20 through 28 import the grouped stream
for their load and preserve the existing cohort imports.

Generate the menus and the replay grid before running the static
import audit or building. This branch lists its packed inputs in
`PhantomInputs.sha256`. For branches using the signed digit proofs,
run WarmDigits to produce the grid and the packed residue certificates.
Check those outputs with `shasum -a 256 -c PhantomInputs.sha256` from
the output directory, passing the path to the tracked manifest. Supply
the generated modules to the build and import audit as staging inputs.
