# W19.48 Generating the Alias29 cache and its validity proofs

At 315d20a4c the imports already supply every argument to both the
cache entries and the proofs. Keep the imports, public names, diagnostics
and readRows theorem. Replace the region from def tab0 through validRows
by a command with an explicit list of theorem names. In the command use
getConstInfo on each named theorem, projecting its right-associated And
spine until the final equality. Reject unknown forms. Accept precisely

    code a b c d e f = v
    markValue a b c d e f base = v

with numeral coordinates and closed Int RHS. Set m to zero in the first
case and one in the second. Rank by folding x ↦ x*r+i from m through
the six coordinates i with respective radices r = 11,5,5,7,7,7.
Check each coordinate below its radix. The last coordinate is recovered by
remainder and the preceding rank by quotient, so the order separates keys.
Reject duplicate ranks. Carry each RHS expression unchanged with its key
and the proof obtained by projecting the imported constant.

For a singleton emit its entry and apply fromGrid or fromMark to its
coordinates and projected equality. This establishes validity at the
leaf. For n > 1 split at floor(n/2), recursively emit the two children
and use the minimum rank of the right child for both fork and branch.
Both children are nonempty and strictly smaller. Inductively branch
proves validity and the minimum of the left child is the returned minimum.
In particular, the strict comparison sends every listed key into the
child containing it. Group by consecutive blocks of 24 before applying
this same procedure to named subtrees with their saved validity proofs.
Elaborate ordinary declarations of type Cache and proofs of T.valid for
each T. The kernel checks the proofs independently of the generator and
the sort. The existing read theorem still covers missing keys.

Run python3 -I -B docs/reduction/scripts/ReaderCacheForms2752.py from
the repository. From 142 imported modules alone after reading the import
list, this reproduces all 978 distinct entries, 41 blocks and the outer
tree byte for byte, including proofs. The checked region is 1,025,049 B
with SHA256 525d89d352ab1ead3ba32c679bc275854b4683654736eba292216d3b1b4d803b.

Exclude every literal RHS token (913,244 B including signs), reserving
the entire literal cut for S4 or its alternatives. Of 111,805 B left,
reserve 31,805 B for the command, name list and overlap with shortening
and whitespace cuts. Model −80,000 B and +20 CPU s (about 20 ms per
entry), 0 μG. The estimate assumes the submission counts source bytes.
Do not combine with another generator for this region. W19.37 and
W21.51 concern upstream declarations. Before adoption measure actual
combined source, elaboration CPU and peak memory, compare ranks and
check all printed axioms. The pilot tests source generation only.
