# Reducing the first-count argument of the prefix weight

At the second start the 574 grouped entries come from 861 raw columns.
Direct raw expansion exceeded a 150 second scratch timeout. The
old-mass function depends on k alone. Reduce that argument before
calling it so that the kernel can share the same calculation across
all states at k. The raw list equality then takes 19.09 seconds with
peak resident size 1,594,687,488 bytes. At this start the seven old
values are all zero, checked separately. Later stages may have
positive old values. The argument reduction still works there,
since withNat returns the same function application in both cases.
