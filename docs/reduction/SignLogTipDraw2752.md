# Repeated tip draws in the logging signer

## Approach

Separate the draw from the list layout. Start at a tip PC with valid
packet registers and readable input. Recover the actual calls and
frame for any nonce, then specialize to the first sibling.

## Estimate

All three layers execute 30 ordinary instructions and an ECALL.
HT0 then uses 13 steps. HT1 and HT2 each need 29 steps including
a second ECALL. Thus the draw takes 44 or 60 steps. The sibling
uses nine words starting at 0x80048, below all node and list stores.

## Proof

Compare the first 31 words of each draw with the original image.
Use ordinary transfer on the first 30, check the ECALL directly and
apply the reply lemma to the concrete writeback. Append the call
lists in execution order. The two frames preserve 0x2008 and every
address outside the packet. To identify the sibling input, trace the
first record store and parent cursor update separately. Neither can
change the nine words or the tree index. The empty sibling gives
nonce zero and its frame header supplies the layer tag.

## Approach for the first matched pair

Reconstruct the installed start, end and modulus of the sibling.
The sibling and its left neighbor each store a record with label
zero. Reuse the one-draw seek lemma on a separate 65-word image.

## Estimate for the pair

Consecutive destinations differ by 72 times a positive capacity.
The right store takes at most 23 steps. The next 25 steps reach
the matched PC, including a five-step branch that selects the two
pointers. Starting from the first tip, the two draws, two stores
and both seeks therefore take at most 236 steps.

## Proof for the pair

Only the first node's end and its parent cursor have changed in the
installed node region. The sibling reads its own start and parent
pointer and the parent's modulus, all disjoint from those writes.
The 32-byte store lies entirely after the first record and below
0xff6000. The five instructions starting at seek index 43 take one
of two paths, each ending at index 99 or 115 according to layer.
Transfer just this segment to obtain the matched branch premise.
The one-draw lemma then gives both pointers, the cursor, and a
frame off the parent state word. Transfer the resulting ordinary
run back to the logging signer, excluding all return stops.
