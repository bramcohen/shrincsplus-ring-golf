# HT3 query agreement for every suffix

Use the suffix invariant of SignLogRetainedTopChain2752. Let j be the
column, f the leaf, es the earlier endpoints seen by the builder and
Y the final endpoint function. The required agreement is pointwise
below j only. The verifier's address has layer 3, tree 0, leaf f and
digit j, with the step passed separately.

## Packets

Both query constructors pack eight little-endian words for one block.
Equality on indices below eight suffices by packWords_toNat and
congruence of the finite sum. The tag and kind are zero on both sides.
Word zero has layer 3 at bit 12, f modulo 4096 at bit 16, j modulo
32 at bit 28, step modulo 128 at bit 33 and the high mask modulo
2^24 at bit 40. For the plain query the mask is the high bit of X.
For the folded query it is high X + 2 high L + 4 high R by expansion
of zipIdx and foldl. Word one is zero. The other six words are the
low and middle limbs of X, L, R in order, with four zeros in place
of L and R for a plain query. Therefore wireF equals the corresponding
ChainDigit.Address.query and wireFold equals FoldRound.Address.query
for the same pair. Answer reductions chainNodeOf, advance and result
all take the same low 121 bits and the same remainder modulo 131.

## Schedules

If j < 13 then SuffixRun of TopChain.step gives PlainRun by induction
on the remaining number of steps, using the plain query equation.

Otherwise write j = 13 + i.val with i : Fin 9. If k+n = 42 then

    SuffixRun (step h f j es) k n X Z →
    Filled h 3 i Y ⟨3,0,f,j⟩ k n X Z.

Induct on n keeping k+n fixed. At n = 0 both relations are equality.
At n = m+1 we have 41-k = m and m < 42. Thus Top.visits_eq supplies
the verifier schedule index p. Its left endpoint is 2p before p = 7
and 13+2(p-7) afterwards, equal in both cases to PairWrite.used true p.
The right endpoint is zero exactly at p = 6 by the odd row padding
rule. So Top.foldPair es i.val m is Absorb.pair for table es at p.
PairWrite.need 3 i ≤ 13+i.val by the delay definition. Restrict the
earlier agreement to this length and use Agree.pair to replace table es
by Y. The folded packet equation identifies this step and the induction
hypothesis now applies at k+1, m.
