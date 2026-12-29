# Supplying the young digits at 2,752

For every front window (k,x,y,0,a,b,0) enumerate the old count z up
to q-k-x-y, with both values of its tag. The original store encodes
each value modulo 2^192 in adjacent slots. Keep exactly that encoding,
including the unused second slot at z=0. Use the original AgeWords
packing function with slot width 198+14(q-k-x). This is at most 590
for the 23 loads. Read the packed word only when it is positive.

A zero packed word has zero in every slot. Hence every guarded payment
in both branches of bill is zero. Every tag price is then zero, and
adding over n proves that its fresh price is zero. Omitting the entry
preserves the weighted value for every continuation, without a bound
on the unencoded prescription.

For nonzero words, induction on the encoding length identifies the
stores. Window projections, slot widths, count limits and the packed
arguments agree by definition. Thus evaluation of the emitted list
agrees with the front enumeration, including at q=k+x+y.
