# Capped termination interface at 2,752

## Approach

Connect the entry and HT2 proofs to the two remaining lower
rows and the owner row. State the top tree, prefix and search
obligations separately. Retain the same tree and marks throughout
each fixed-hash execution.

## Estimate

The HT3 segment from 0x5808 to 0x1010 receives 609,051 blocks
and 4,288,985,052 ordinary cycles. The HT2 prefix receives
3,075,642 ordinary cycles. The remaining bounds are exactly the
individual row allowances of SignLogCapRows2752.

## Proof

At the top cut, call the entry lemma. At Pay, supply the prefix
and search to the HT2 row lemma. Its first successor predicate
is AtHT1 and the second is the incremented cut. Supply the
remaining three fixed segments to Rows. Assemble with the key
evidence, installed windows and verifier termination. The
result is conditional on the listed component proofs.

## Counted search

The search field takes HasCounts at the launch and returns a
CountedRun at the same row price. This combines the builder and
search charges. Its report includes the tables at the result PC.
