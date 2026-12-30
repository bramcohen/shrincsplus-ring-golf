# HT3 frame depth transitions

Keep the statement of HT3Frames2752.depths, for i : Fin 823,
j = i.val and D = origin j shifted left one bit.

    if w (j+1) = D then origin (j+1) = D ∧ level (j+1) = level j + (-1#64)
    else origin (j+1) = origin j ∧ level (j+1) = level j

At zero the log convention gives origin 1 at both indices and D = 2.
The false arm holds by computation. Otherwise put d = log2 j. The
defining logarithm bounds give 2^d ≤ j < 2^(d+1). Hence the shift
has natural value 2^(d+1) = 2^d * 2 ≤ 1644. Neither the shift nor
the conversion of j+1 wraps, so equality of the tested words is
equivalent to j+1 = 2^(d+1).

In the true arm the logarithm at the next index is d+1, by the same
bounds at the new power of two. Its origin therefore equals the tested
word. Subtracting d+1 from 8 is subtracting d and then adding negative
one in the word ring. This step includes the wrap at j+1 = 512.
In the false arm j+1 is still strictly below 2^(d+1) and at least
2^d, so both fields are unchanged.

The standalone original finite proof spent 718 ms in type checking
and reached a sampled 587 MB. The symbolic proof needs one test
at zero and the two interval arguments for all other indices.
