# Retaining the top leaf builder at the first seek

Strengthen the joint startup witness by retaining a predicate TopStart h seed r.
It says that r.getMem 0x2008 is zero and that some s,t satisfy
LeafAll.Returned .sign h seed s t and, for each word address q in
[0x80000,0x92000), r.getMem q = t.getMem q.

Use exact_run_index in boundedJoint. It gives the original simulation,
the two protected intervals, and the equality of the packet tree word
to t.getMem 0xb2008 at the same output. Returned.saved and the call
setup's index field make this word zero. Parent.keep transports it to
the seek. For a triple address, BelowHeap applies up to 0x92040.
Parent.keep applies because the two exceptional words are 0x9a000
and 0x96018, both beyond this interval. Thus the original leaf builder
witness works for all triples at once. No appeal to determinism of
two differently stopped runs is needed.

Keep this conjunct alongside the actual FirstSeek through the joint
return and the subsequent walkCopy. The existing prefix, cost and
bank conclusions are projections of the stronger statements. A
historical request v with StaticCopy r v has zero tree word, and
the same triple words as t. Indeed a triple has nine aligned words
at 0x80000 + 72*f + 8*k for f < 412 and k < 9. Both halfwords are
FixedRead below 0x92000. Apply mem_of_halves and compose with the
startup equality. Returned.written f hence gives the single outcome
whose exported registers supplied all three endpoints for this tip.

The auxiliary owner initialization uses the same projection principle.
When OrdinaryRows is supplied jointly with Front by firstSeeksWithRows,
keep both witnesses at the same left initial state a in Origins.history.
Only the empty-cache constructor needs this extra argument. Every
other transition transports the existing package unchanged.
