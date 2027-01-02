# Constant score grids for the reader

## Approach

In Uniform2752ReaderGrid, let e denote lostMass and d denote debit.
Keep the installed rational score x unchanged and put its signed
residual x − e − d into the constant fee. No sign condition is imposed
on that field by GridBounds. The source inequality already takes the
positive part via castQ.

## Estimate

The estimated additional charge is zero μG. The construction is uniform
in the grid size and the denominator of e. It needs no enumeration.
Packed cost and time remain unmeasured.

## Worked argument

For 0 ≤ e ≤ 1 use t = e.den and m = e.num.natAbs. Then t is positive,
m = e t by clearing the denominator, and m ≤ t. In Fin t mark the
first m elements unusable. Projecting their values gives a bijection
with Fin m. For any positive side length N and nonempty population Ω the sum of
a constant y over the grid is |Ω| N² y, by three constant sums.
Its normalized mean is y by cancellation. With X = x and no marks,
the right side of path for debit d = a + b becomes

    (e |Ω|) N² + |Ω| N² (x − e − (a+b)) + |Ω| N² a + |Ω| N² b
    = |Ω| N² x.

Take N = 2^128. For n = Q−6 and f = floorQ take the exact terms
a = 2^(−1500) + 3115008 · 2^40 · f · e and b = 6 n f². The source
comparison is precisely the positive-part cast of x − e − d bounded
by the panel mean. Transfer still uses x. For empty rows one can take
Ω = Unit with every point usable. The payment comparison is a gap.
