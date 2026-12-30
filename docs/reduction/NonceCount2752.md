# Counting on the physical PM grid

Continuation of NonceRun2752, Counting the projected menu. All
counting measures below are unconditioned unless a specific
projection fibre is indicated.

## Exposure of a single comparison array

Take a fixed embedding of the array's finite input set I into
ring packets in D. On a completed destination z keep the base
and the destination table with just those packets zeroed. Write
A z for the restriction to those cells. Apply grid_pm with the
predicate that the kept data equal a specified t. This predicate
is stable under replacement at all the packets by function
extensionality, separating image and complement. With g equal
to a point indicator every restriction has the multiplicity of
the zero restriction. Regroup any sum of real weights by the
restriction to get the identical formula over the reals. This
derivation does not assume product structure after a success
test, nor does it replace the stored destination by an earlier
table in the exchange.

Consequently if a real-valued function has sum bounded by that
of another on each fresh array at every fixed t, their sums
over all copies satisfy the same inequality. It suffices that
for each nonempty fibre one may choose the two test functions
there, since empty fibres cost zero. In particular any event
included fibrewise in a test of fraction at most r has count
at most r times the population. This gives a common transfer
lemma for row moments, occupancy and clipped exposure.

## Conditional means on a full independent array

Enumerate the input set I by indices 0 through n−1. For F on
word arrays put R_i(z) equal to the average over an independent
array t of F applied to the prefix of z of length i and the
remaining suffix of t. R_0 is the constant average and R_n = F.
The expression changes with the prefix alone. Suppose changing
one coordinate j changes F by at most c_j. Couple adjacent prefix
lengths with the same t. The two arrays differ only at i. Thus
the absolute difference of the means is at most c_i by summing
the two signed inequalities.

For any weight g depending only on the prefix of length i,
sum g(z) R_(i+1)(z) over z. Exchange coordinate i between z
and t. This is an involution, preserves g and converts the
spliced input to the one for R_i. The double sum therefore
equals the sum of g(z) R_i(z). Take g(z) equal to the exponential
of scale times R_i(z) minus the scaled initial mean. Distribute
the difference and the constant scale to obtain the centered
identity of clippedTail. This uses no tail independence after
testing previous equalities. Use the existing clipChange bound
for the single-coordinate constants.

## Mean and clipping

Use the two-coordinate involution from NonceRun on any finite
index set, including the current row. In the equality count use
the sharper bound 63 fee / 64 on atom. For each i,j the weighted
test has expectation at most (63 fee / 64) u(i) w(j). When i=j
the test is zero, otherwise this follows by the two-coordinate
estimate and nonnegative weights. Sum and use that each weight
vector has total one.

To compare with the clipped statistic, multiply the two bucket
sums for each output y and interchange finite sums. For a fixed
pair i,j the inner sum over y has only the possible term y=g(i)
and that term occurs exactly for g(i)=g(j). Subtracting the
diagonal therefore gives offDiag. Clipping decreases each of
the two nonnegative bucket masses and keeps the subtraction
unchanged. Thus the clipped mean satisfies the same upper bound.
Combine with the prefix calculation to obtain the 2^(-4095)
exception fraction for the clipped test.

When each output bucket has size at most 2048 and both vectors
are light, each mass is at most 2048 times 2^20 fee, exactly cap.
Clipping is then the identity. For each fixed output y apply
bucketMoment with hit a := project a = y and p := atom. The
two bounds are the singleton atom estimate and n ≤ 2 times the
alphabet size combined with atomBounds. Apply occupancyTail.
Outside the per-output exceptions and the clipped exception the
unclipped offDiag is at most fee.

## Backward image counts

For a fixed target label start with its singleton. In reverse
application order take preimages through the rows of the prior
composition. After i steps denote the resulting set by S_i(z).
At each step require only that S_i depends on the projection
erasing that step's row and S_(i+1) is the full inverse image
of S_i under that decoded row. In particular this holds if the
rows are fixed mutually disjoint injections into ring packets:
the earlier rows of the backward calculation all survive each
later erasure. No independence of the two backward paths from
one another is needed.

Fix the erased projection at step i. On its fibre let s=S_i.
The number of words projecting into s is at most the word count
times |s| atom. Apply rowMoment with input alphabet size D to the
test project a in s. Its exponent D |s| atom (exp t − 1) is at
most (1+2^(-56))(exp t − 1)|s| for nonnegative t. This gives the
preimageTail step by the preceding real sum transport. With at
most fifteen rows, the fraction of copies with |S_k| above
2^20 is at most 2^(-4095). A zero-length path gives a singleton.

For a path followed by an injective embedding into the current
row index set, each resulting index has at most one prior target
label. If that label is y the word fraction on the index is at
most |S_k(y)| atom by the same word count. Thus outside the bad
preimages the distribution is Light. On each current-row fibre
both input distributions stay fixed. If either is not light,
define the clipped event to be empty. Otherwise its conditional
fraction is bounded by rowClip. Occupancy needs only row size.
Apply the common transport, then comparison, then rare. A test
index can depend on the site, degree and the two possible fixed
opposite inputs. These are union indices, not random restrictions
of the fresh rows.
