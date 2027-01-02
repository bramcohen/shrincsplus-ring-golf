# Exact tail evaluation by folded entrance

The reference schedule has 1183615 matrix occurrences but only
1610 tail keys (book, support, forced day, high and previous caps).
A tail key does not depend on slot prices. Its matrix contribution
depends on those prices only through the common cap and on the
arrival vector only through its maximum P. This allows exact
polynomial evaluation with no intermediate rounding.

## Statement

Let K and M be a well-formed Matrix input with M.tail from Core.tail.
For every folded entrance a, folded destination h, tag t and degree m
let A(a,h,t,m) sum all the second components of terms of degree m
in tail rows with the displayed first three fields. Set

    D = 2^512,   p = P ∸ 32a,
    C(a,m) = ∑_{h,t} A(a,h,t,m) D^(2h+t),
    Z(a) = ∑_{m=0}^{14} C(a,m) p^m.

Compute Z by Horner, skipping leading zero coefficients. Replace
all tailParts at (a,h,t) by a single entry, skipping zero digits,

    [(a, unit6 h (3t+2) (cap * ((Z(a) / D^(2h+t)) % D)))].

After gather this gives **the same matrix**, including row lengths
and the order by increasing h. Thus roundedValue is unchanged for
arbitrary subsequent blocks and first mixtures.

## No carry and exact equality

For true entering count c, m extras and forced indicator e, the sum
of all survivor coefficients is 16^(c+m+e) times the support size
to power m by evaluating the polynomial at one. Pruning by exits,
destination limit and mark only reduces this sum. The integer scale
is at most MASS divided by that power of 16 (without the support
factor), by 16^(c∸k), and by (4096·32)^m m!. Destination scaling
is at most 16^11 since (after,l) is (18,7) or (12,4). With P≤65536
one (c,m) contributes at most

    MASS · 2^44 · 2^m/m! ≤ MASS · 2^45

to the sum of all evaluated digits. Indeed the support has at most
four days and 2^m/m!≤2 by induction after m=1. There are at most
29·15 choices, and MASS=14!·2^416 < 2^453. So even the sum is
strictly below 2^507. This argument also bounds each coefficient at
p=1. A partial Horner suffix at any p≥1 is bounded by the full sum
by nonnegativity, and at p=0 it is a single coefficient. The slot
cap is applied **after extraction**. Including it inside a 512-bit
digit would invalidate the argument.

Distribute the finite sums defining Z and extract each digit using
the bound. All original terms at one folded entrance evaluate at
the same p because tailParts reads the already folded c field.
The sum for a key is positive iff some original extra is positive.
Both representations therefore create the same nonempty groups,
even if cap were zero. At fixed h, add6 adds coordinates, so
distributivity of multiplication by cap proves equality including
the case of both tags at the same h. Core entries are untouched.

## Measurement

Run python3 -I -B docs/reduction/scripts/JointPackedTail2752.py.
The SHA256 covers stdout. Across all selected keys the largest digit
at P=65535 takes 465 bits. The script also compares every destination
and tag at P=0,1,128,1024. The lane values use the grouped reference
coefficients. Raw counts use the original polynomial recurrence.

| Operation or object | Once per key | Once per matrix occurrence |
|---|---:|---:|
| Unmerged tail rows before evaluating p | 2407459 | 1206516836 |
| Distinct (a,h,t,m) terms | 372371 | 200262950 |
| Distinct (a,h,t) groups | 53622 | 30153764 |
| Occupied packed coefficient words | 88117 | 60069774 |
| Horner multiplications | 117499 | 78046002 |

These are operation counts before reuse by exact price, not a
runtime speedup. The multiplication has a scalar of at most 16
bits at P<65536. In the nonempty books the packed operand has at
most ten 512-bit digits. Book zero has no support, c<29 and m=0,
so its tail is empty. Construct words from shared definitions,
not hexadecimal payload. A kernel benchmark is still required.
