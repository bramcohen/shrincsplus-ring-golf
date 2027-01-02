# Nonce-aware correction to ReaderLinkPackets2752

The earlier leaf formula is valid only for LeafDispatch.Packet.
For Verifier.Leaf.Packet at layer 0, leaf 0, tree 0, nonce 1, zero
nodes, the second header is 2304 + 2^33, whereas the old formula
gives 2304. The class htLeafFirst alone forgets the nonce.

Use the classifier only to select the branch. Read word 0 from
the actual query, shift it left then right by 24 in 64 bits,
and add 1024 twice. Copy word 1. Supply answer limbs in positions
2 through 5 and zero the rest. The query_word lemma and the verifier
Packet.header theorem give exactly Packet.repeatQuery. Use Packet.input_head
and Packet.again_head with words_tag0 to classify both stages. The
class fields contain leaf modulo 4096. In both cases the nonce is
(word 0 / 2^33) mod 128 since layer < 4, nonce < 8 and the high mask
starts at bit 40. These equalities allow a target indexed by layer,
tree, leaf and nonce. The unpack proof is unchanged for arbitrary
header words. The public key branch is unchanged.
