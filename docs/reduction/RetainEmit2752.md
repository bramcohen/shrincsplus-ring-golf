# From packed rows to sparse lists at 2,752

The packed row bound permits one unpacking per vector of early masses.
For each of the two output bits and four tags, read the c+1 digits of
the packed row at spacing 1363. At most 8(c+1) entries are generated,
at most 232 for q at most 28. A zero packed word emits no entries.
A zero digit emits no entry even when another digit is positive.
As in the packed evaluator, the tag becomes zero when s=c.

At a digit of weight a and state w the singleton has value a F(w),
exactly the guarded payment. Induct on the number of digits.
Appending lists adds values, hence appending the four tag lists and
then both bit lists gives the two parts of the packed price. Scaling
by the common row multiplier commutes with evaluation. For a split
vector append the low list to the high list scaled by 2^590.

These identities are independent of the size of the packed price
digits. Bounds on those digits are needed when connecting the packed
row to the original walk, and are inherited from the row proof.
