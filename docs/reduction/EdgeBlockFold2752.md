# Generate the edge table from its row checks

In Uniform2754OutsideTripleEdgeTable keep all chunk statements
and their kernel decisions. Replace the 32 decimal block literals
with a backward vector pass. Initialize V[1024]=2^170.
For b=1023 down to 0 put

    V[b] = ceil((2^170 · coeff(1024−b) · 2048²
             + 20500 · ∑ e in menu b, coeff(skip b e) · V[nextPos e])
             / (13^36 · 2048²)).

For level i in the menu put h=2^(9−i). The token coordinate
x is at least floor((b+h)/(2h)). Thus b+h<2h(x+1) and
b<(2x+1)h. Also b<1024. Consequently nextPos e>b, so by
descending induction every read is already present. The new
row satisfies checkRow by multiplication of the ceiling
inequality by the positive denominator. All later rows are
unchanged and their checks continue to hold.

For t<32 use the sum of V[32t+j] shifted by 171j over j<32.
Outside the table return zero as before. Check V[b]<2^171
before treating packed extraction as exact. Alternatively the
original chunk decisions on the generated integers already
certify the required row inequalities. No forecast is used
as a replacement for the final checks.

Run `python3 -I -B docs/reduction/scripts/EdgeBlockFold2752.py`.
All 1024 fields and all 32 packed words match at 315d20a4c.
Output SHA256
`7ab813a252a7da25007f1e8ba412f46fe659c62d31c764e0917251ee3f72308a`.

G9.7 neutral 0 μG. Count 52149 decimal digit bytes less 8000 B
for construction, giving −44149 B or −35763 B after reserving
15% of the entire 55901 B for SourceStructure row 9. At 20 μs
twice per menu entry, 36927 entries cost about 1.48 s. Allow
+2 s for an indexed shared vector including packing. Medium
risk. Rebuilding separately in each decision can cost more.
If the time gate binds, compare keeping the literal table
against a measured shared build before adoption.
