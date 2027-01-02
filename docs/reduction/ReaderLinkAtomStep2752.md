# Recovering a leaf slot from the paid trace

Read the first two words of Atom.query using Atom.read and Atom.parts.
The first is Atom.word and the second is upperDigits. A first atom
has kind 1, layer k, leaf j, zero second index, nonce n and a
three-bit mask. An again atom has kind 9 and mask zero. Neither
header is 3, so frame_eq rules out framing. Apply words_tag0 and
divide by 2^33 modulo 128 to recover the classifier and nonce.

For the first atom with loaded inputs I, step at answer x gives
the again atom at x. Indeed leafNext drops the high mask bits
and adds 2048. This is the tip tag equation repeat_header by
associativity of word addition. Word one is unchanged. The last
six words encode x by six_answer. Apply read_query.

Given a recorded cell equal to a verifier first or repeat packet,
use paidHit.tip_record. The join and callback cases are impossible
by the packet's low header bits. In the remaining case classification
and nonce equality identify layer, tree, leaf and nonce, and distinguish
the two alternatives. For a first read this recovers the recorded
canonical first query. For a repeat it recovers a recorded first
query with answer x whose step is the verifier repeat packet.
There is no need for injectivity in the payload of a first query.
