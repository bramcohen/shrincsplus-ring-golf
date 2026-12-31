# W19.52 One dictionary for both executable Alias29 row families

At 315d20a4c all 146 marked summands occur among the 85 unmarked
summands, counting distinct expressions for inclusion. Together they
use 27 distinct atoms. Retain ordinary definitions and dispatchers in
the original modules. Generate only the 65 six-argument definitions
from this dictionary using a shared command macro. Preserve all
multiplications by zero and all tests, even when redundant. This
keeps the existing conversion proofs applicable.

For each atom take the guard index g into nxyzw, with zero meaning
unguarded. In argument position i from zero through three, bit i of
m chooses the corresponding variable in xyzw when set and n when
clear. Let c index [0,1,2,4,8,16,32] and let e be the exponent, zero
or one. Store (((16g+m)·7+c)·2+e). Successive divisions with remainder
by 2, 7 and 16 recover the four fields uniquely by their bounds.
Build cnt b applied to the selected arguments times the parenthesized
product of the indexed coefficient and v^e. If g is positive wrap
that expression in the test n ≤ variable g with zero false branch.

Index atoms by first appearance using ASCII 65 through 91. Use 64 to
terminate a definition, including empty sums. At each terminator
fold the preceding atom list to the right under addition with final
zero. By induction on the list this preserves the exact addition
tree. Use the same local binders b v x y z w and n := cap b+1.
Generate central then front and back in order of s from 0 to 4
and mode 0 then 2. Generate markC at depths 1 through 4 then markA
and markB in order of s and depth. Keep the original placement
relative to dispatchers. The macro must bind occurrences hygienically
and emit the same names in Alias29.FastRows.

Run python3 -I -B docs/reduction/scripts/ReaderRowAtoms2752.py.
The round trip recovers 14597 bytes exactly, SHA256
65cde06b879efde5c919330ccc97e956292172894ddd1cac2e08f6ea3cc4910e.
The decimal dictionary occupies 128 bytes and the stream 296.
Reserve 8173 more for the macro, invocations, spacing and name
overlap. Model −6000 B, +2 CPU s allowing about 30 ms per declaration,
0 μG. This excludes W21.46 proof blocks, evaluation declarations and
all dispatchers. Confirm retained definitions, conversion, actual
source size, CPU, memory and printed axioms before adoption.
