# W19.76 Generate the entire SmallSeed table from the alphabet

At 315d20a4c the 54 words of Uniform2754SmallSeed can be generated
using the existing alphabet and the six parameter triples from
W19.53. Retain the zero default, low, lookup, all checks and printed
axioms. Emit ordinary numeral arms for data. This removes the need
to store the tagged seed literals including the private reused word.

The projected S import graph matters here. Uniform2754SmallProfile
is redirected from SmallBase to SmallSeed and Uniform2754ChainBinsLookup
already reaches SmallSeed. Importing the finished SmallBuilt planes
or the lookup module into SmallSeed would create a cycle. Use a local
elaboration helper on Alias29Alphabet alone, which has no other local
predecessors in the projection. Read the elaborated constants if
W19.69 is applied. Maintain the existing verification path from the
actual packed planes to low, independently of that generator.

For each table s reconstruct the prefix counts and signed differences
as in W19.54, then the four fields a,v,c,d by the explicit coordinate
rules of W19.55. Put X = a+Rv, Y = c+Rd with R = 2^256. Start
45 signed accumulators at zero, indexed by k,m with k+m ≤ 8.
For each nonzero weight h initialize A = h. For k from zero through
eight initialize B = A, then for m from zero through 8−k add B
to accumulator (k,m) and multiply B by Y. After the inner loop
multiply A by X. Induction gives A = hX^k and B = hX^kY^m on entry
to each respective iteration, even for zero bases. Thus the final
accumulators are precisely the signed moment evaluations.

Check each final accumulator is nonnegative and below R^(k+m+1).
Extract its k+m+1 little-endian radix-R digits by quotient and
remainder. Reject any digit ≥ 2^192. For fixed k place digit i
from accumulator (k,m) at bit offset 192(9m+i) in the output word.
Since i ≤ k+m ≤ 8, the fields are disjoint. Every unused position
is zero. The SmallBank base operation consequently returns exactly
the generated digits, and lifting those digits back in radix R
recovers the accumulator. No assumption about the signs of the
individual row contributions is needed. Retain the kernel replay
checks rather than relying on the generator's range tests.

Run python3 -I -B docs/reduction/scripts/ReaderSeedForms2752.py.
All 397530 signed contributions give 1710 extracted digits. Each
of the 54 reconstructed words agrees in full, including padding,
with the existing decoded seed. SHA256 over indexed hex results is
09e5eae11605e3ad878dc0a1f0e056f8c5d122d00f399bdef20c3395a2b48f99.
The imported pilot reads original targets for comparison only.

From the 31756 B of large literals reserve 13756 B for the local
generator, imports and integration. Model −18000 B, +20 CPU s
of elaboration at about 50 μs per contribution including setup,
0 μG. No kernel time credit. This concerns the seed alone, outside
the SmallV and replay regions. Check the combined dependency graph,
final bytes, generation, peak memory, replay and printed axioms.
