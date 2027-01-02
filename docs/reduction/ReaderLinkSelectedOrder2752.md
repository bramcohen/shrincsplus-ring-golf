# Two-word test at the selected row

Fix an issued upper Search with result tag one and a Picked trail.
Take a submitted leaf packet with the same layer number, tree and
leaf index modulo 4096. Assume its two reads are observed, with
their actual replies, and that the low 128 bits of the verifier
node equal the packCell at the chosen depth-zero pointer.

If the two memory words are a and b then packCell.toNat is
a.toNat + b.toNat * 2^64 by disjointness of the two halves.
This is precisely HT3.value at the pointer. The low 128 bits of
the verifier node determine it by LeafAnswer.bound. Apply
leaf_node_of_low with packCell.toFin. The 129-bit reportNode is
therefore the verifier node. By issued_report_node this is the
node in inverseRecords. Split the layer into ht2 and ht1 to get
the row hypothesis of observed_order and use that theorem.

This is a conditional comparison of the submitted packet to the
actual selected path. There is no premise that a candidate record
contains either query or has any particular node, and no premise
about which signing call observed the packet. The assertion does
not infer a match of arbitrary submitted nodes from issuance.
