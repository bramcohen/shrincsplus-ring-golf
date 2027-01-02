# Reading the exact trace that saved the selected marks

The existential dispatch in CommonEnds suffices for exported limbs.
It does not identify the pre-export table of an independently extracted
trace. Keep a stronger conclusion in commonTable. For every ResultLeaf
at the same seed, tree and indices, quantify over *every* entry cut u
and terminal v satisfying the five entry steps, unchanged memory,
AtChain at zero and Via to v. Then ActiveEnds l v ys holds.
The proof of commonTable uses exactly these data from the second trace
and never uses the final dispatch to compare endpoints. The original
existential follows by specializing to ResultLeaf.trace.

Three-limb equality is injective. Test indices below 64 against the
low slice, indices 64 through 127 against the middle slice at i−64,
and index 128 by distinguishing the two high words 0 and 1.
Thus for every chain the node produced by MarkLaw.chain equals ys d.

For Via starting at j with j ≤ d < chains l, fix the column d law and
a predicate which is available at setup given x4, x9, tree and Earlier.
Induct on Via. When j<d, propagate the coefficients by Chain.coeffs,
x27 and x4 by the register frame, x9 by Chain.next, and the tree by
the chain memory frame at 0x2008. When j=d use Via.frame on the
current path to transport the earlier columns backwards from v.
Apply MarkLaw.chain to obtain all the recorded suffixes, replacing
the output by ys d using injectivity. The endAt case is impossible.

Use Built.origin and All.Built.visit to take the selected ResultLeaf.
The entry relink changes neither tree nor seed. AtLeaf supplies the
tree, coefficient table and leaf index at the five-step cut. The
selected pointer test makes the flag zero. The remaining export,
batch and group frames move all saved marks to the builder's end.
This step still needs the selected builder's own buffer frame through
the subsequent heap search to reach the callback.
