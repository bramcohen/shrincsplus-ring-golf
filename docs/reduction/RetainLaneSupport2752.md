# Trimming the inner terminal price sum

## Approach and estimate

In FloorLane.body the hot and cold coefficient reads impose two
opposite bounds on the inner index. Keep exactly their intersection.
This drops terms before constructing either packed integer and uses
no table of checked zeros. Counting each admissible (b,x,p,t,D) once
with the uniform minimum degree gives 1,274 inner positions at load
six and 462 after trimming. At load 28 the respective counts are
3,559,140 and 1,344,330. These counts omit flags and state weights.
They measure loop lengths, not kernel time. They follow by taking
0 ≤ x ≤ b ≤ q, 0 ≤ p ≤ min(25,b), max(0,p+x−b) ≤ t ≤ min(p,x)
and minimum ≤ D ≤ b−p, then summing D+1 or the interval length below.
The proof is uniform and only needs the single numerical inequality
17^28 < 2^128.

## Packed support

Set B = 2^128. Say an integer has a representation of degree n and
mass m when it is a finite sum of terms a B^(29j+i) with i+j ≤ n
and the coefficients a sum to m. Use single terms and binary addition
as constructors. Products add the degree bounds and multiply masses,
by distributing over addition on both sides. Each base factor has
terms at (1,0), (0,1), (0,0) with coefficient sum at most 17. Thus
any product of n such factors has a representation of degree n with
mass at most 17^n, including the empty product.

Let n < u+v ≤ 28 and J = 29v+u. None of the terms has exponent J,
since taking remainder and quotient modulo 29 would give i=u and j=v.
Split the sum into a low part at most m B^(J−1) and a multiple of
B^(J+1). This claim follows termwise by exponent comparison, and is
closed under addition by adding the two low parts and the two
multipliers. As J is positive and m ≤ 17^n < B, the low part is
strictly below B^J. Dividing by B^J and taking remainder modulo B
therefore gives zero. No injectivity assumption about the packed
coefficients of other degrees is necessary.

## Application to both lanes

For an allowed hot choice the sum of the three exponents is x because
the selected bits i+j do not exceed x. Both quiet choices have the
same degree bound, so their truncated difference also vanishes above
x. For a cold choice let N = q−w.k−x. The guard gives a+b+c+e ≤ N,
a+b ≤ w.y and c+e ≤ the available third age. Hence the clamped counts
Y and Z in coldPack satisfy a+b ≤ Y, c+e ≤ Z and Y+Z ≤ N. Cancelling
the selected bits in the seven exponents gives N. Disallowed choices
contribute zero and maxima preserve the zero conclusion.

Write b = q−w.k. In the body of the lane, t ≤ p, t ≤ x, p+x ≤ b+t,
p+D ≤ b and k ≤ D. For q ≤ 28 both degree queries are at most 28.
The hot query has degree t+k and the cold query has degree
p−t+D−k. Thus the exact inclusive bounds are

    max(0,D+p−t−(b−x)) ≤ k ≤ min(D,x−t).

Discard the upper suffix by the hot result, and the lower prefix by
the cold result. A truncated difference handles an empty range. For
larger q retain the original definition. The comparison is independent
of the fee and applies before the terminal diagonal reindexing.

## Substitution into the width comparison

For each t in Fin 28 the load t.val+1 is at most 28. In each diagonal
piece substitute the trimmed cells for lane. The pointwise equality
of cells proves equality before applying the tagged sum. Substitution
through both sums of the diagonal and the equality of diagonal and
triangular prices in RetainDiagonalPrice2752 then give the same price
at every state and both incoming flags. This substitution leaves both
the initial and the propagated masses unchanged, so groupedScore_eq
identifies the new sum with replayScore. Consequently an upper check
on this sum directly proves withinPublished at the same t and width.
This step requires no new evaluation of the mass tables.
