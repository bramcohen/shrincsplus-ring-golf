# Projected mass in the terminal mask sum

The signed rank calculation in [terminal selection](RetainSelected2752.md)
can use a list of nonzero points shared by all charges. At block seven,
the [generator](scripts/RetainProjected2752.py) finds 2,338 points with
total mass 23,120 among the 10,000 points in the four nested sums.

For each fixed x, concatenate the singleton lists in y, z, w order,
omitting terms with zero mass. Concatenating those ten lists in x order
gives the complete list. The signed value of an append is the sum of
the two signed values by associativity in the integers. Induction on
each range therefore recovers the four nested sums for every charge.
An omitted term contributes zero before any sign or natural number
conversion. Each fixed-x equality can be checked independently using
the original projected masses.

## Reusing a pair of evaluations

For a fixed (k,E,L,due,mask) with E+L at most five, let f be the
nonnegative rank evaluation for either value of the version bit.
Record the two naturals n = f(1) and z = f(n+1) for each version.
Then the digit of index s is exactly (z / (n+1)^s) modulo (n+1)
by the definition of the original digit. This includes n = 0.
For larger E+L the original free evaluation still applies.

Start with the function that computes those four naturals. Replace
one key at a time with its literal tuple after checking equality at
that key. Function extensionality and a case split on the key give
equality after each replacement. Thus the original selector and its
cached version agree for all three start modes, regardless of which
keys were tabulated. No assumption on support is needed.
