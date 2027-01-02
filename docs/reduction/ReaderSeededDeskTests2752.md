# Signing, padding and frame tests for the exact seeded paid copies

Use the shared rows and the actual accepted mask from
ReaderSeededDigest2752. Fix the family C indexed by every seeded
member and suffix. For i in this family, C i is the ordinary
paid copy, with game and head from seededCopies, and tag b
equal to seededPaidTag i.1 by seeded_copy_selected_tag.
Use (seededRecord b).selector as the fixed fibre.

## Signing

For every history es and message m the ordinary payload is

    (C i).payload es m =
      ((C i).lookup m).bind
        (fun k => (sharedCatalog ... b k).bind (fun row => row.pack k)).

Expand ordinaryReply on the installed shared direct data. Replace
the full signing opening by C i's lookup using seeded_shared_lookup.
The catalog is sharedData.catalog, defined by the selected tag.
Substitute seeded_copy_selected_tag. This equality computes the
whole option, covering missing rows and unsuccessful packs.

Now fix a visible test key (b,E,m,l). Choose as the value of
UniqueAt (SignAt C b E m l) the result of the displayed bind
at l and b. Unpack any SignAt witness; its lookup and tag
equalities give exactly this result. It is safe that the
formula needs no history once the opening has been supplied.
Different openings need not give the same result.

## Padding

The low byte of padding is 255. ordinaryLow applies before
any matched-desk construction, so the answer is the ordinary
hash at padding. For two PadAt witnesses with the same tag,
seededCopies_originalAlignment and hash_off_headers give
equality of the padding words. Byte 255 is outside all four
headers in that lemma. This proves UniqueAt for PadAt,
including the case with no reached padding reads.

## Frame

If frame q = some l, frame_eq gives q = msg l.1 l.2 and
msg_low gives byte 3. Thus ordinaryLow identifies the answer
with the ordinary hash at that address. The existing
seededCopies_frames is the exact equality of that hash to
(seededRecord b).selector (l, (C i).digest l): the digest
projection of C i is the recorded head. No compatibility
assumption on the target desk is used in this proof.

## Desk consequence

For unframed nonpadding ordinary words outside the four tracked
headers, use paidWords_of_headers and the original alignment.
Thus a supplier for Compatible (WordAt C b E q) at the tracked
headers suffices to build Tests C selector. Apply the existing
sufficient theorem for the desired bid family on these same
copies and selectors. The resulting desk matches every copy.
This step leaves the tracked unframed-word cases explicit.
