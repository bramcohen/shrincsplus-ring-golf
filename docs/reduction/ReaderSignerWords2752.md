# W19.67 Encode the remaining signer code words after block sharing

At 5f12e83796 the two pinned signer modules have the same source blobs
as at cae8a714ff. Work only on the final submission copy, after the
canonical generators. Preserve both complete code lists, both checks
of the installed images, the changed list and the common payload.
The source generator emits literal block arguments. No decoding or
change of instructions occurs at machine execution.

Use W19.66's alphabet of ASCII 33 through 126 excluding double quote
and backslash, with digits numbered 0 through 91. Start a separate
dictionary for this stream. Read the 7964 words of SignImage2752 in
order. Next read the 134 replacement words of SignLogCode2752 in
the existing changed index order, then the 42 appended words.
Each word is an unsigned 32-bit integer. Emit each new word in five
base-92 digits most significant first and append it to the dictionary.
For a repeat at index i emit 60 + i/92 and i%92. New words start
below 60 since 2^32 ≤ 60·92^4. All 2431 dictionary indices fit
the 32·92 reference range.

Induction on tokens recovers the exact input sequence. A fresh
word decodes by positional expansion. A reference decodes by
quotient and remainder using the already equal dictionary prefix.
For the second list, copy the first, then overwrite each specified
index once. The pilot checks that these indices are precisely the
strictly increasing list of differences on the common prefix.
Consequently both changed and unchanged positions agree. Append
the suffix. Regroup the first sequence in 124 blocks of 64 and
a tail of 28, and the second in 125 blocks of 64 and a tail of
six. Each block natural is the sum of its fields shifted by 32
times the local index. By disjointness the existing blocks function
recovers each field.

A shared command can emit the first block constants and the second
list's differing block constants in the common dependency, using a
private copy of the index list if necessary. Keep the two original
blocks calls in each module and W2's common references. Reject any
invalid reference, width, index or trailing input. Check every
block against the original source before finalizing the submission.

Run python3 -I -B docs/reduction/scripts/ReaderSignerWords2752.py.
It compares all block naturals and verifies both instruction hashes
against the original headers. The 23573-byte stream has SHA256
cb39ac9a153eddb0034987bc480a1509dda43a8c583a5dfae1ecc5a15f872479.
After stripping all leading zeros, excluding hex prefixes and
removing the second copy of all 86 W2 shared blocks, 83443 hex
digits remain. Reserve 10870 B of the 59870 B difference for
generation, imports, extra names and the index list. Model −49000 B,
+6 CPU s allowing about 0.7 ms per token, 0 μG. No bytes are taken
from payload, changed, W19.66, or either prior sharing cut. Reprice
if either image drops out. Measure final source, generation, peak
memory, kernel time and printed axioms before adoption.
