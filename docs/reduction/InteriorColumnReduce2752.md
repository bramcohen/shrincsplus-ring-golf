# Checked packed columns for direct price arguments

## Approach and estimate

Repeat the packed column experiment from InteriorSlotCost2752
on the scalar price arguments with fully expanded stages.
The representative layout has counts 8, 36, 48 or 49, 1.
Currently it visits 8 + 64 + 64 + 1 digits with around five
primitive arithmetic operations per visit. Use 3 + 6 + 6
packed halves with around twelve primitives each, three
guards and a direct final residue. The mask constants depend
only on width and stage, permitting reuse between slots.
This might save 0.3 to 0.6 s of the 3.94 s first-band check.
Compare before adding the import of the vector proof library.

## Math for the proof

Truncate z to n lanes. For n = 1 take the low lane. At width
zero or n > 64 keep topDigit. At the remaining widths w+1
choose k = 3 for n ≤ 8 and k = 6 otherwise. Mask the truncated
value with (2^w − 1) times stripe (w+1) (2^k). On mismatch
keep topDigit. On equality guardIff yields a number below
2^((2^k)(w+1)) with every digit below 2^w. Thus vecDigit
reconstructs the truncated word exactly from its digits.
Apply reduce_le with stride one and position zero. For each
bound b it says that the low lane of the result is ≤ b iff
all 2^k digits are ≤ b. Induction on the number of digits
gives the identical characterization of highest. Hence they
are equal. The truncation lemma extend_highest then identifies
this result with highest z (w+1) n. Express each half with
primitive Nat operations, definitionally equal to half, and
use the unrolled reductions at k = 3 and k = 6. Rewrite the
three scalar column functions by this identity before applying
their existing correctness results. The fourth does not change.

## First measurements and isolation

The new timing comparison passed for the first band, but
took 4.44 s against 3.85 s for the unchanged evaluator under
the same background load. Do not add the vector proof imports
on this evidence.

To locate the remaining cost, record each of the 272 ordinary
calls in the Python replay of the first band. For each call
give the same ten natural arguments and grouped tariff to
priceA and compare the ten donors and fee with the reference.
Use one declaration so exact repetitions can be reused. This
omits the forward dependencies and the per-site rounding
entirely. The expected kernel time is 1 to 2 s if price and
site work account for comparable amounts. These literal calls
are for timing only. They do not prove that site evaluation
produces the supplied arguments. Interpret the comparison as
a guide to which phase to optimize, since literal inputs also
change the cost of expression comparison.

## Isolated price result and argument evaluation

All 272 donor vectors and fees passed in one check at 1.51 s
(1,128,912 KiB process peak). Against the 3.85 s full band,
this leaves appreciable cost outside the isolated price calls.

Next test passing the ten already rounded natural arguments
by case analysis. For a natural x and continuation f, split
x+1 with value f x at zero and f n at successor n. This is
definitionally f x since x+1 is the successor of x. At a
closed input, reduction of the arithmetic addition may expose
a literal to the continuation, so that equal arguments can
share the calculation. Nest ten such calls at the price
boundary. Replacing the resulting function by the original
one is justified by the same equality ten times. In the best
case the 272 calls can collapse to the distinct price tuples
for this band. Even if 20% coincide this saves only 0.30 s
at the measured price rate. Test before extending the scheme.
