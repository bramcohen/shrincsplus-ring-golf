# Direct transition without regrouping deposited states

This paper replaces the four high-load moves after sliceStart. It
also gives a projected rounding rule dominated by the more expensive
individual state rounding of [GroupedPair §2](Uniform2754WorkerThreeGroupedPair2752.md).
The only prices required during these moves are the same empty-mask
sliceTick reads. No change to the two terminal books is required.

## State at a cut

Use q≤28, stages b=3,4,5,6. Write r,d for ratio 0 b, and r',d' for
the next ratio, using (1,1) after stage six. All denominators are
positive. Write the old state as (k,x,y,z,f,m,h) with lit count k,
ages x,y,z, three bits bounded by those ages, and p=q−k−x−y−z
free positions. Let w be the nonnegative state mass before the
current step, including any common scaling. For each (k,x,f,m)
store the homogeneous polynomial of degree q−k−x−m

    F_m(Y,U,W) = sum w d^(q−p) Y^(y−m)
                   (W+4U)^h (W+2U)^(z−h) (dW+rU)^p.

Sum over y,z,h. Thus only two exponents need storage. The coefficient
of Y^(y−m) U^e W^(q−k−x−y−e) is the mass after choosing e free
and age-three entrants in total. The d^(q−p) factor ensures a
selection of g free positions has factor d^(q−g) r^g. The positions
not chosen from either group are all free one step later. This last
fact permits forgetting z and h. Drop impossible indices rather than
using a truncated exponent for them.

## Two consecutive choices in one substitution

For each fixed k,x,f construct

    H(E,L,V) = sum_{m=0,1} d'^(k+x+m) (1+4V+4L)^m
                 F_m(d'(1+2V+2L), d'E, d'+r'V).

An absent m component contributes zero. Then [E^e L^t]H is already
a univariate word for the next free and age-three arrivals, before
applying the current price. Indeed the marked age-two position, if
present, contributes 4L when chosen now. Otherwise it contributes
1+4V as the new marked third-age position. Each ordinary second-age
position gives 2L or 1+2V. Hence t sums the same dualBatch choices
with the correct residual mark. The new free count is

    p' = q−k−x−y−e = q−(k+e+t)−x−(y−t).

The explicit factors of d' have exponent k+x+m+(y−m)+e=q−p',
and the remaining free factor is (d'+r'V)^p'. No choice at the next
stage has been counted twice. In particular the mark from x has
not yet been used.

## Rank action

Let c=k+e+t, n=e+t<26. Define two survivor polynomials for g=0,1

    R(k,e,t,g)(J) = sum_{j=0}^c sliceTick(shelf,16,b,∅,k,n,t,j,g) J^j.

For fixed c,x,f form the single product sum

    D_g(J,V) = sum_{k+e+t=c, e+t<26} R(k,e,t,g)(J) [E^e L^t]H_{k,x,f}.

For j≤c let k'=j, x'=c−j and f'=g. The contribution to the next
F_f at (k',x',f') is

    Y^(x−f) sum_{v=0}^{q−c−x} [J^j V^v]D_g U^v W^(q−c−x−v).

This is exactly the definition at the next cut, since the new second
age is x and its mark f. For g=1 and j=c the rank is zero. All other
output indices are valid by t≤y and e≤q−k−x−y. Each stored coefficient
has unique source panel c=k'+x', x=exponent(Y)+f, f equal to the
new age-two mark, and j=k'. Thus the arrays need no sort or associative
lookup after this contraction. Induction on b proves equality to
the ungrouped prefix recurrence by distributivity. The batch version
follows by expand_eq and adaptive_eq at the continuation at each cut.

After stage six, use the same formula with (r',d')=(1,1). For fixed
k',x',f' the first wordColumns mix is just

    sum_{f=0,1} (1+4V)^f F_f(1+2V,V,1).

Indeed the new age-two selections now join the new age-three and
free selections with no distinction. The coefficient at V^i is the
mass of (k',x',f',i) for wordNext. This also removes the last radix
grouping in wordFirst.

## Rounding and implementation order

For rational prefix masses divide each exact step by d^q 2^500 as
in prefix_eq. Alternatively round the two rank lanes separately up
at shift 32+8n, align to shift 232, and divide by d^q 2^232. Starting
with shift-32 upper masses, round the next projected coefficients up
to integers after division. The stored quantity includes the next
integer d' factors. This dominates projecting the unrounded true run,
by positivity of every coefficient operation in H and D.

It is also bounded above by projecting the state-rounded replay with
the same lane prices. If a matrix P has natural entries and a vector
v has nonnegative rational entries, then

    ceil(P v) ≤ P ceil(v)

componentwise because the right side is integral and dominates P v.
Use for P the projection defining the next F. The preceding equality
holds for every state vector, not only the true one. Inductively the
projected input is dominated by P applied to the state-rounded input.
Apply the positive update, then this inequality, including at the
boundary after stage two. Thus no extra rounding budget over the
existing individual state method is needed. This comparison does
not assume the projected rounded vector itself has a state preimage.

For a natural evaluation choose a power of two exceeding the sum of
the input products evaluated at one for each panel. Pack J with stride
one and V with stride c+1. The digit j+(c+1)v is isolated by j≤c.
No product of two polynomials in the same variable occurs in the
outer product. One may reverse the two strides to make a contiguous
V row for each j. For H, fix e first. With N=q−k−x−e−m, write
a_i=[Y^i U^e W^(N−i)]F_m. Evaluate

    sum_{i=0}^N a_i A^i B^(N−i),
    A=d'(1+2V+2L), B=d'+r'V

by the homogeneous Horner recurrence S₀=a₀, Sᵢ₊₁=B Sᵢ+aᵢ₊₁ A^(i+1).
Multiply by d'^(k+x+m+e)(1+4V+4L)^m and sum over m. Total degree in
V,L is at most q−k−x−e. The radix at one suffices for the resulting
word, with stride q−k−x−e+1. These formulas avoid storing a
three-variable array.

## Size and kernel estimate before Lean

There are 438138 products per stage per flag over q=3,…,28. Sum
(1+[x>0]) choose(min(25,c)+2,2) over c+x≤q and q. The sum weighted
by (q−c−x+1)(c+1) is 31387060 digit positions. At q=28 the two
counts are 67041 and 6464835. This counts zero panels too. With both
flags and four stages the dense layout uses 3505104 products. Even
at 100 microseconds per product that would use 351 seconds before
Horner steps, rounding and terminal fees. The model at 500 microseconds
would exhaust the whole budget. Estimate 55–110 kB of source for the
projection, preservation, grouped rounding and pack/unpack proofs.

A scratch arithmetic probe can use c=11, q−c−x=8 and stride 9.
Use J coefficients (2^227+13j+1) and V coefficients
(2^480+17v+3) and radix 2^720, scaling the first factor by
a small integer for reuse tests. The product at one bounds every
coefficient. Compare the packed product modulo radix minus one
to the scalar value at one with the same reduction. This tests
the arithmetic rate only. It supplies no premise of the proof.
The direct comparisons still require their terminal valuations and
the Walk checks are separate.

### Synthetic arithmetic check

For the indicated profile, adding i to each packed factor (and its
value at one) for i=0,…,2047 took 167 ms for the 2048 products and
checksum. Multiplying the first packed factor by 1+i mod 8, meaning
1+(i mod 8), before those additions took 52.5 ms for i=0,…,511.
Both kernel checks used no axioms. Sampled process-group peaks were
470712320 and 383664128 bytes respectively. At these rates the
3505104 products would take 286–359 s excluding construction,
grouping into panels, rounding and the terminal calculation. The
residue test checks the arithmetic scale only. A full panel needs a
radix chosen for the sum of products.

### Small-population check

Run `python3 -I -B docs/reduction/scripts/SourceDirectTransform2752.py`.
This seeds all 8701 legal states across loads 0 through 9 with positive
integer masses and uses synthetic rank prices. At each of four cuts it
checks equality with the projection of the explicit state expansion,
and compares projected rounding to state rounding with divisor
1024 d^q. It also checks the final mix. The explicit mix must count
the choices among m+h marks with their binomial multiplicity. For
example selecting one of two weight-four marks has total weight eight.

The SHA-256 of the sequence of sorted exact tables encoded as in the
script is `5539b5e72beede2bc25fa9830885d9997e164650bdc177d8b52d83594c72151e`.
This exercises the identities independently of any histogram values.
