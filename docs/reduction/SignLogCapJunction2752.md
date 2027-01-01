# From the scan call to live query limbs

A nonempty labelled bucket at the scan call supplies the next partner.
The scan updates one cursor word. Require the current record to be
separate from that cursor just as for the partner list. Both label
records then survive the store. The side bit determines their order in
the callback pair. The resulting trace retains a witness for the
remaining list, available for a later resume proof.

One call, up to thirteen helper instructions and five instructions
routing the pair cost at most nineteen instructions. At the call sites
the signed JAL displacement must land at the common scan routine.
The check reconstructs each displacement and verifies the return PC
and the bound for every helper length.
