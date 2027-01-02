# Stored terminal words of the actual lower builder

Fix a physical lower builder, the tree and seed from its incoming
state, and the coefficient and schedule witnesses over reference
table (H). For a leaf (f) and a final digit (j), set
(c=mathrm{plain}(l)+6+j). The builder's (3j), (3j+1), and
(3j+2) words at that leaf form exactly the terminal node of
digit (c) in `BuilderReplay.reference`.

To see this, use `Builder.sourceResult` at (f) and
`BuilderReplay.leafFacts` on the resulting physical leaf run.
The first theorem identifies the three words with the leaf
result, and `Dispatched.output.words` identifies them with
the three export-source addresses. For word (3j+r) the
export-source address is `endpointAddr c + 8*r). This address
equality is finite arithmetic for the three layers, three
digits, and three offsets. `leafFacts` gives `EndRead` for
the reference end node (X) at exactly (c). Its first two
limbs are the low and middle extracts of (X), and its last
limb is bit 128. Their natural recombination is (X)'s
natural value by quotient and remainder at (2^{64})
and (2^{128}). The top quotient is 0 or 1 since (X)
is a 129-bit node.

Now `reference_last_packet` gives a query visited on the
mixed reference walk and identifies (X) with
`chainNodeOf` of its reply. The node's natural value equals
`project` of that reply: the first extract contributes the
low 121 bits and the upper extract is reduced modulo 131;
the sum is below (2^{129}). The query is classified, so
mixing leaves its reply equal to (H)'s value there.
For these terminating digits `c` is the endpoint digit and
`rounds l - 1` is `stop` of that layer.

Apply `scheduled_terminal_of_undo` to this visited query and
use scheduling itself to identify (H)'s reply with the
physical reply there. Thus each stored triple equals the
projection of the corresponding canonical endpoint of
`UpperWalk.undo raw H D`. `Builder.cut` supplies the
physical lead and built witnesses. Together these give
`TaggedLeaf` with that inverse snapshot's endpoint tag.
The analogous placed version gives the measured snapshot's
tag directly when (H=u.placed). For a different fitted
source the inverse-snapshot endpoint agreement remains an
explicit premise.
