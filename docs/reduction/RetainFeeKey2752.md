# Sharing rounded terminal prices at 2,752

Keep q, d, the mask, due count r, b, s, p and D fixed. The four remaining
tariff arguments A, t, bit and k can be replaced by two numbers

    y = if bit then t else t-1
    h = min(q,s+p) + (q-s-b+A-t) - k.

Here every subtraction is truncated and the parentheses matter. As a
size estimate set s to zero and vary b from zero to q, p up to min(25,b),
D up to b-p, t up to p, A from t to b-p+t, k up to D and both bits.
Counting distinct (b,p,D,y,h) before filtering zero coefficients gives

| q | raw tuples | distinct keys |
|---:|---:|---:|
| 6 | 3696 | 897 |
| 9 | 22022 | 4282 |
| 12 | 86632 | 14042 |
| 19 | 892584 | 103939 |
| 28 | 7118280 | 607513 |

The rank factor depends on y and vanishes for j greater than s+p.
For remaining terms j is at most min(q,s+p). Expansion of the neutral
cell gives recent minus k equal to

    (q-j-(q-s-p) + (q-s-b+A-t)) - k = h-j.

Both dot products use the age arguments only through this difference.
In particular the maximum defining tailSleep uses that same difference
after subtracting the extra count. All other accessed cell fields are
unchanged. For a canonical representative take t'=y, bit'=true,
A'=h+y, k'=min(q,s+p)+(q-s-b). It has key (y,h), even when the
representative is outside the enumeration. It is used only to evaluate
the total price function. The equalities hold before topDiv, so the
same cache works for every grid precision without any additional tick.
