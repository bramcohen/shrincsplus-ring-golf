# Restoring the support sum (6.2.2.13)

Fix a target rank a, block b, B : Nat and a mask input M. Let
d count the j in List.range 4 with M.support.testBit j, let Z
be the fold accumulating 2*2^j on those j, and let X = 16*d − Z.

    evalAt B 0 (alternatives M (rankToken b a)) =
      (X + Z*B) * radix b

For a token starting at r ≤ 4, singleEval and runMarginal give
((16−2^r)+2^r*B)*radix b. This uses only the binary degree bound,
which follows directly from rankAtom. The alternatives list is
concatenation in date order. Evaluation is additive. Define a
second fold accumulating 16−2*2^j on the supported days. For any
prefix the two accumulators sum to sixteen times its supported
count, since each increment 2*2^j is at most 16. Thus the second
accumulator is exactly X including empty support. Apply induction
over supported choices with the arbitrary starting list and
accumulators, obtaining the displayed identity. No knowledge of
rank-word multiplicities beyond the radix enters this sum.
