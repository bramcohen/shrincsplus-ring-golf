# Combining the actual tokens (extraction)

Take any duplicate-free enumeration xs of all tokens B(4b), with
one padded word per token. Fold the corresponding observed rank
atoms by Exact.combine, starting with (15,0,1). The result equals

    (physicalMask k a r b, (centersAt k a r (4*b+4)).card, 1).

For the first coordinate prove by induction on the list that each
low bit is true iff it is true in every listed observation. Use
Nat.testBit_and and the four true bits of 15. Then physicalRank
identifies the mask by unpackFour.injective.

For the second coordinate, at each token the contribution is one
if its label is centered at the end, and zero otherwise by
physicalEnd and the Boolean range. On a duplicate-free list the
sum is the cardinality of the corresponding filtered token set,
by inserting the head. Its image under blockLabel is exactly the
terminal center set by centerToken, and the image has the same
size by blockInjective. The third coordinate is the product of
ones. Thus the equality holds in any order, in particular the
compulsory token, entering tokens and then ordered extras.

For any rational test F on atoms multiply by the product of
padding indicators and average the padded inputs. The result is
F of the displayed physical atom times the product in paddingProduct.
Off support a zero factor kills the integrand. This substitution
therefore also holds for signed tests, with no monotonicity needed.
