# Degree support of cold profiles

The [profile replay](RetainColdJoin2752.md) iterates only over the
triangle u+j ≤ n, where n = 6-c-x. The original nested lane sum also
visits some points outside that triangle. These terms need a zero
coefficient proof before the cached profiles can omit them.

Write A and C for the numbers of warm and cold flags. For an allowed
choice, n ≥ A+C, the warm capacity is at least A and the available
third-age capacity at least C. Hence Y = min(y,n-C) is at least A
and at most n-C, and Z = min(available,n-Y) is at least C.
The seven exponents of the cold product are therefore nonnegative
and sum to n. The four Boolean exponents are at most one.

Use the original factor and digit extractor on the three unmarked
exponents and four Boolean flags. Only products with total at most
five need testing since u+j ≤ 6 by the lane bounds. For each such
product the extracted digit is zero whenever u+j exceeds the total
and is at most six. Taking maxima and adding the disallowed zero
cases preserves zero. This proves the shortened lane sum without
any assumptions on tariff values.

The [digit check](scripts/RetainColdClip2752.py) covers 360 choices
of exponents and flags, testing 4,266 digits in total.
