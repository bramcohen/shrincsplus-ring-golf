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
