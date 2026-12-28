# Three terminal families at degree eight

## Approach

Form one list of weighted affine offers for each terminal family
c from zero through two, pair of required slots a,j and sign. Store
only the core and offers zero through two, since the fourth offer
vanishes for every such family. Both incoming flags reuse this
list. The calculation uses the shorter center series through
degree 8-e-l instead of 28-e-l.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_atoms.py`.
The [replay](scripts/late_direct_atoms.py) compares 4,070 fine and
pooled entries per family with exact rates. The respective list
sizes summed over masks and signs are 8, 130 and 1,512. With 20
bits per component each entry takes 180 bits. The three maximum
bit lengths of the dynamic base are 152, 161 and 163.

## Math for the proof

Each slot contributes a pair of natural coefficients for the
constant and linear parts of its offer. The four pairs include
the core. The ninth component is the marginal weight times the
selected sign weight. Discard zero products. Evaluate the stored
pairs at the desired radix and use the resulting offers in the
price of the mask. This is the same expansion as the terminal
column, with the factorial and flag terms independent of the
stored row. Summing over lists concatenated in coordinate order
therefore gives the signed component of the batch. One can check
the lists before evaluating any powers, by direct equality to
the projection of the alphabet and the slot formulas. The stored
lists are shared across all splits and both incoming flags.

For e+l at most eight put L = 8-e-l. Take X to be the unsigned
batch evaluated at (1,1) plus one, separately for each sign. The
joint reading identity applies with k at most L and the output
digit s at most k+e+l. The stride L+e+l+1 is nine. Reading the
center slot first, then the output digit in base X, thus gives
the same answer as the longer series at the requested position.
Subtract the negative component after digit extraction. The
previous fine and pooled tests now apply directly.

## Lean assembly

The low and high digit checks cover each of the nine degrees for
both incoming flags. The first three offsets use the stored rows.
The fourth uses the direct digit formula. The case split in
`LateDirectTermCases` depends only on the digit checks and their
tables. The separate proof in `LateDirectTermTables` combines these
four results with the row identities to establish `TermValid`.

Run both commands from the repository root to regenerate the split.

```
python3 -I -B docs/reduction/scripts/late_direct_term_valid.py --cases > src/LateDirectTermCases.lean
python3 -I -B docs/reduction/scripts/late_direct_term_valid.py > src/LateDirectTermTables.lean
```
