# HT3 launch through the first seek

Use the shared four-instruction caller and the transported builder
from `SignLogHT3Builder2752`. After the builder returns, instantiate
the frame installer, first descent, first tip and reload directly
at their capped code windows. The legacy returned-leaf predicate
supplies the three endpoint triples for the first packet.

The replay in `SignLogHT3Clear2752` reaches seek at 0x5a3c with
the saved link and stack restored. Its instruction count is below
the launch ceiling. For the proof the frame installation costs
at most 60,915 cycles and the descent costs 163. The first-entry
bound through storage is 61,149 instructions and 61,296 cycles,
including the installation and descent. Reload adds at most 29
to each. The four caller steps and builder bring the totals to
31,226,465 instructions and 89,047,877 cycles. The final hash
brings the count to 380,724 blocks. The arithmetic is checked by
`scripts/SignLogHT3Launch2752.py`.

`HT3Builder.signer` uses an arbitrary fixed reply function, with the
legacy loaded-state predicate and an execution equation on the
capped image for any residual fuel. This proves the launch only.
Subsequent visits to the seek loop need their own progress proof.
