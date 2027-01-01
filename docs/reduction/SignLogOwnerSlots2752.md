# Normalized owner inputs at 2,752

## Approach

An owner call in the stage model installs a target and cursor in a
freshly decoded state. Its earlier tree walks were evaluated separately.
Do not require the normalized call to contain the physical walk records.
Instead use the initial empty slots and check both packer inputs against
the same profile. The signatures themselves may differ.

## Estimate

There are 180 triples of 24 bytes each beginning at 0x70000. The path
occupies the last 36. Of those, 4 to 6 come from the current owner.
The other 30 to 32 can be zero. In the first 144 triples only 69
through 143 inclusive are skipped, with the ring nonce at 138 replaced
during the opening. All these zeros fit the corresponding ranges.

## Proof

Preserve the interval [0x70678,0x710e0) through startup and the paid
decode. The installed words are below the interval. The ring copies
and owner scans provide frames covering it. Split at 0x70d80.

For path slot j in walk order the wire index is 35 − j. Earlier slots
retain both limbs, and the last slots receive the owner quotients.
The identity between height plus cursor and 36 partitions the slots.
The high padding word of every slot stays zero. This gives a typed
path without a witness for any earlier walk.

For the head, compare the salt, guard and 44 ring sibling triples.
Opening reads replace fields 2 and 3, fields 48 through 68, and field
138. A valid physical ring nonce is below five, so both upper limbs
are zero. The two sibling records, the winning marks, and the low
nonce value therefore suffice to match all replacements. For every
other field from 69 through 143 the normalized value is zero, hence
bounded above by the physical value. Apply the physical strict bounds
pointwise. This argument assumes the stated read agreements and
leaves their derivation from the paired execution separate.

The resulting typed return uses the checked instruction windows of
SignLogOwnerReturn2752. The uniform bound through the pending halt
is 84,845 steps, or 84,846 including the halt. It applies only after
selection and supplies no bound for the earlier search.

## Agreement on the owner descent

Compare only the entries reached by the physical offer. At most six
pairs contribute. The initial pair is in registers 17 and 18. Each
step chooses the same side from the same row bit. Equality of the
packed child pointers at offset 16 therefore propagates pair equality
down to bit zero. The two sibling limbs at offsets 0 and 8 determine
the label for the path slot. Their equality transfers the physical
bound to that slot. This comparison leaves unrelated menu entries free.

The final chosen pair supplies the root of the two opening selectors.
Shared selector bytes and both child pointers at each level identify
the half and quarter nodes, including their siblings. It suffices to
compare payloads at the physical sibling addresses, the nonce at
offset 48 of the selected quarter, and the records at the 21 winning
mark addresses. The two fixed ranges [0x70000,0x70030) and
[0x70060,0x70480) cover exactly the unreplaced head triples below 48.

## Selection at a paired callback

The first two query words depend on 4328 and 4320. The remaining
four payload words are the labels at the two root pointers. Equality
of those six inputs gives equal oracle answers. By the decoded
selection criterion, a hit depends only on that answer, the target
and the veto. The two refusal counts need not agree for this
equivalence. This proves selection at the paired callback, conditional
on reaching both callbacks. It does not assert equal scan lengths.

## Entry to the ring

The normalized owner starts at the instruction after the HT0 reveal.
The single jump from 0x20ac to 0x69cc leaves registers and memory
unchanged. The normalized decode also supplies the height and the
degree bounds needed by the menu. Its six salt and digest writes lie
below the loaded tables. The three installation writes miss both
5120 and those tables, preserving the degree and cap certificates.
This gives the normalized ring preconditions with a one-step charge.

## Salt padding and copied words

The salt has two data limbs and a zero pad at 0x70010. This
additional word must survive startup. The bound below 2^92 forces
the physical pad to zero. For the normalized run use the initial zero
and the frame through startup, pay, decode and installation. At the
seek, the guard is copied from 8192 and sibling j from 8288 + 32j.
Only offsets 0, 8 and 16 of each source are needed. Sibling j lands
in triple 4 + j, leaving triples 2 and 3 for the opening.
