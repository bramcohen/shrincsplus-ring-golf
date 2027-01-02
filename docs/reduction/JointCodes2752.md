# A time invariant for the change accumulator

In Bands.Dated let Slot c t d say j < t ≤ j+6 and either d=t-j or
d=t-j+6, where j=c.2.2. The first alternative lies in 1 through 6 and
the second in 7 through 12. Thus a code determines its day uniquely.
Write Future c b d for existence of such a day at least 4*b.
Write CleanAt c b Z for distinct first components in Z, all Future c b.

```lean
theorem stateCodes (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (b : ℕ) (hb : b ≤ 11) :
    CleanAt c b (((inputs k q c a).stateAt b).2)

theorem uniqueCodes (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (b : ℕ) (hb : b < 11)
    (fi : FlagIn) (hf : fi ∈ (matrixBlock c a b).flags) :
    ((alternatives (inputs k q c a) b fi).map Prod.fst).Nodup
```

For each local position l, emit returns zero, one or two distinct codes,
each for day 4*b+l. Induct over a duplicate-free list of positions.
Disjointness of the head codes and the tail follows from day uniqueness.
Map through toBlock, which preserves codes. All local days lie in
[4*b,4*b+4), so no local code occurs in a Future c (b+1) accumulator.

qaddChange either leaves the key list unchanged or appends a key after
a failed find. In the second case prove absence by list induction.
Consequently folding it over any list of future codes preserves CleanAt
even when different flags emit the same code. The second component of
qflagStep at the first block is empty. Otherwise its keys are those of
the next accumulator followed by local codes. Both sets are Future c b.
Induct through the flags from an empty accumulator, then backwards from
stateAt 11 via state_step. Finally prepend zero to the disjoint concatenation.
Slot excludes zero. These arguments require no prices or assumptions on
matrix contents, including the choice of which forced operations exist.
