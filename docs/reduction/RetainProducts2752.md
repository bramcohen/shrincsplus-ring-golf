# Exact products for the refined Walk tariff

Use the correlation and two triangular transforms from section 5 of
Uniform2754WorkerThreeWalkBill2752. The arithmetic stays in naturals.
A product on two arrays of length at most 29 can replace up to 841
scalar products. This is an operation count only. In particular each
word costs the sum of the digit widths and the kernel must still
evaluate its inputs. Test a short asymmetric correlation and all the
output indices of a transform against independent sums.

For lengths m and n let S and T be the sums of the input coefficients.
Use one more than the binary logarithm of (S+1)(T+1) bits per digit.
This covers S, T and ST even for zero inputs. Extend both arrays with
zero. Every convolution coefficient is bounded by T times the prefix
sum of the first extended array, at most ST. Thus WarmDigits2752
applies up to each requested index. Reversing the left array through
degree d and reading index d+z gives the correlation with shift z.
Terms beyond d vanish and reversing the remaining sum restores the
original order.

For length L+1 use b(j)=L!/j!. For j ≤ n ≤ L multiply the identity
b(j)b(n-j) = L! b(n) choose(n,j) by j!(n-j)! n! to check it,
then cancel the positive factor. Thus division by L! b(n) is exact,
including n=0. For each query first transform the reversed sequence
weighted by powers of 2048, reverse the output, weight by powers
of seven and transform again. The first reversal yields the dot
with the shifted power of 2048+X. The second transform expands
the extra factors of 7X in 2048+8X. Keep the single tariff ceiling
outside both products and inside the flag and rank sums.
