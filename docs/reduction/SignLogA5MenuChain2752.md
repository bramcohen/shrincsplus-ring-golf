# Transporting the eight menu requests, with marks and exact instruction counts

The full MenuChain.Path remembers its total block count but does
not certify every intermediate header. Use the two one-request
lemmas start and onward instead. For a Path with zero blocks,
induction gives ordinary Steps with its actual counts. For a Path
with one block, split by induction at its unique request. In a
composition one side has zero blocks. Append or prepend its Steps
to the decomposition of the other side. The result has ordinary
prefix and suffix, the real source at ECALL with mode zero and valid
arguments, and length prefix+1+suffix. The suffix starts at writeHash
of that exact input. This statement needs no alignment of the Path's
expression tree.

If two ordinary runs from the same state end at ECALL they have
equal endpoints and instruction counts. Induct on the first run.
The empty/nonempty cases contradict ordinaryStep_ne_ecall by
uniqueness of fetch. In the step/step case uniqueness of ordinaryStep
identifies the successors. Apply this to the split prefix and the
explicit pair or unary setup. Therefore the split request has the
Prepared.input from that setup. Transfer the prefix and suffix
separately using the common 79-word code at 28712 on the two images.
For start the prefix is 31, request at 28836 and suffix 12 from
28840. For onward it is 14, request at 28944 and suffix 10 from
28948. The suffix ends at 28988 in both cases. This avoids any
assumption about jumps across an ECALL. Both requests have first word
hdr regardless of tag or triples. When hdr = 256·pos+231 in naturals,
ring_permitted proves the leaf guard. This equality follows from
OfferAt.pos at header setup since pos<2^48. Apply goodHash at the
actual request, and the ordinary empty trace on the two checked
runs. No property of the oracle is used.

For the remainder at degree counter n use induction on n with
AtDegree, the same header, and a return link outside the owner exit
windows. Transfer degree with at most five steps from 28988. On zero
transfer exit with five from 29008 ending at the saved link. Above
zero use onward as proved above, preserve the link by the register
frame and recurse with one fewer unary request. Keep the existing
mark invariant. Below the wanted degree the answer uses the marked
triple at dest+24, untouched by the hash scratch. At the wanted
degree three stores set it to the current triple. At higher counters
the inductive answer applies. The surcharge at n+1 plus the remaining
surcharge at n equals three if d≤n+1 and zero otherwise. Thus the
tail uses 7+27n+3·[d≤n] instructions, with n requests. At n=7
the starting pair adds 44, giving 243 with eight requests. Combining
the Done frame with the initial Scratch gives the original link word,
root triple, mark triple and flag. Two Ready inputs with equal pair
loads, header, serial base, degree and nonce have equal spec by
unfolding. The current destination and x1 can differ between lanes.
