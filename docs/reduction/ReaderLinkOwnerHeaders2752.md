# Owner receipts exclude key queries

The existing predicate permitted alone does not exclude key
queries. For example a merge with two zero inputs has first word
0x80003200 and no row, so permitted holds for every address.
The same issue occurs with a ring header whose degree and row
do not name a recognized ring class. Requiring a nonempty row
for every such header would overstate the packet lemma.

Strengthen the owner predicate good only, keeping the ordinary
permitted condition and additionally excluding residues 512 and
2560 modulo 4096 of word zero. These are the only possible key
residues by classifyWords. Empty lists and concatenation preserve
the strengthened predicate, and goodFinish projects the original
permission. The two canonical characterizations use the same
strengthened predicate for the individual hash step.

The owner trace has four types of nonempty contributions.
Both the stamp and chain ring packets have residue 231 modulo
256. The owner offer has residue 4 modulo 4096. The owner root
has residue 1280 and both paths of a child join have residue
1536 modulo 4096. Each excludes both key residues. Keep the
original ring permission theorem as a projection for the deep
operand use. The successful and failed owner receipts inherit
the property without any condition on the output.

Pass recurrence of any key query through the actual receipt by
throughTrace. After keyChain, the owner split gives either a
failed attempt with recurrence, excluded by last payment, or
a returned offer with recurrence, excluded by noOfferRead.
Thus under a successful top no key query can occur anywhere
in the signing program. This implication does not require that
the signing program produce a signature.
