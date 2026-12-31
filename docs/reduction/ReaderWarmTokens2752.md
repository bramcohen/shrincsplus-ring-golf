# W19.50 Recovering both WarmPolicyData2752 arrays from printable tokens

At 315d20a4c the 312 planes each have ten little-endian 10-bit
indices. In scan order the first appearances of nonzero indices are
exactly 1 through 746. The data array consists of 747 applications
of expand to words of 12-bit records. Generate both arrays together
at elaboration time from one ordinary string. Emit the original Nat
literals, expand applications and Array constructors. Leave policy,
default values and all validity and downstream cost checks unchanged.
No runtime decoding is needed in the kernel.

Use digits 0 through 84 encoded as ASCII 35+d except that 57 maps to
33. This avoids double quotes and backslashes and is injective.
Read 3120 indices. Token 0 emits zero. Token 1 emits the next fresh
index and increments the fresh counter, initially 1. Tokens 2 and 3
copy from ten and one indices back respectively. Any t ≥ 4 consumes
one more digit u and emits 85(t−4)+u. In the encoder choose these
cases in order, with the last case using quotient and remainder of
the index by 85. The invariant after each index is equality of the
entire prefix and the next fresh counter. It holds by the prefix
invariant at the copy positions and by division with remainder for
explicit indices. Ten fields below 1024 reconstruct each plane, which
was checked below 2^100.

For each data word start with hi = 256. Read records from the low end.
A record is 16·lo + C[c], with lo strictly below hi. Here

    C = [0,1,2,4,5,6,8,9,10]
    G = [1,2,14,6,5,3,4,30,12].

If hi−lo = G[j], emit 9j+c. Otherwise emit 81 and the quotient and
remainder of 9·lo+c by 85. Set hi to lo and continue until the
remaining word is zero, then emit 82. The escape payload fits since
9·256 ≤ 85². At the decoder, tokens below 81 give j,c by division by
nine and hence lo by subtraction. Escape payloads recover lo,c by
division by nine. Both branches therefore restore hi for the next
record and the exact next 12 bits. Induction on the remaining records
gives the entire original argument to expand, including the empty
word encoded by 82 alone. Reject invalid copies, nondecreasing lo,
out-of-range fields, leftover digits or missing terminators.

Run python3 -I -B docs/reduction/scripts/ReaderWarmTokens2752.py.
It checks all bounds and both declarations byte for byte. Plane and
data tokens cost 3351 and 9945 bytes respectively, with combined SHA256
0c78703f7fc024efa842947e518272c867e0beebd605884ded377fb3be49ce3d.
From 33576 source bytes deduct 13296 token bytes and reserve 9280 for
command code, quoting, shorter names and spacing. Estimate −11000 B,
+4 CPU s at about 0.3 ms per digit, 0 μG. This excludes all header
credit and shares no inputs with the cost level files in W19.14.
Only apply if WarmPolicyData2752 survives integration. Verify post-
minification bytes, CPU, peak memory and printed axioms before adoption.
