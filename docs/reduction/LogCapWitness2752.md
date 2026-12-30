# A fixed decoder witness for capped termination

See bramcohen/w12-cap-local, docs/reduction/LogCapLocal2752.md
and docs/reduction/scripts/LogCapLocal2752.py for the obligations
and checked arithmetic. This is the direct construction there.

[The paid launch](../../src/SignLogCapPaidWitness2752.lean)
returns the intermediate state of the 310-step decoder and retains
its actual Steps witness. Choose the intermediate predicates of
Rows after fixing that state and the original Paying witness.
Apply counted_exit at a fixed decoding on each request. Its hit
preserves that decoding in Following. Its miss reaches the final
cut. Thus the owner receives the actual decode path, the Ring
facts on that same state and the count table on the ring input.
No reconstruction of digest fields from coordinates is required.

The launch costs at most 424+5634 ordinary, followed by 715253559
in the first row. The other rows use their existing ceilings.
[The larger entry price](../../src/SignLogCapLocalWitness2752.lean)
spends at most 4+4408522852+55530 ordinary and 609051+1 blocks.
Bind the installed scan, paid rows and rejection to get Local.
Combining this with key evidence and the fixed verification bound
gives termination conditional on Witness for every hash and input.

Witness still requires the packed HT3 return with both outcomes,
counted lower reports and the owner continuation. In particular the
fixed decoder witness resolves only the preservation issue at that
boundary. It supplies no search estimate by itself.
