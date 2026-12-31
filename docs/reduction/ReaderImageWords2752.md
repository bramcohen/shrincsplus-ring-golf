# W19.66 Compress the three retained shared code words

Apply after ImageSharing2752. Its projection leaves one full natural
for each of Keygen, Sign and Verify. This cut concerns only those
three remaining hex digit strings. It excludes the deleted copies,
CODE slices, section proofs, SignImage2752 blocks and all data bytes.

Traverse 1357, 3322 and 1843 fields of 32 bits respectively, low
field first in each word. Keep one initially empty dictionary across
all three images, indexed by order of first appearance. Use the 92
printable ASCII characters 33 through 126 in order, omitting the
double quote and backslash. Map them to digits 0 through 91.

* At a first occurrence emit the field in exactly five base-92
  digits, high digit first, and append the field to the dictionary.
  Its first digit is below 60 since 2^32 ≤ 60·92^4.
* At a repetition with index i emit 60 + i/92 and i%92, using
  integer division. This fits for i < 32·92 = 2944.

The first digit therefore determines the token length and the
dictionary update. Induction on the decoded prefix preserves both
the exact sequence of fields and dictionary order. In the first
case positional expansion is exact. In the second case division
with remainder recovers an already constructed index. At each image
boundary reset only the output accumulator. Rebuild the natural
by summing field j shifted left by 32j. Since each field is below
2^32 there is no carry between fields. The fixed lengths preserve
even a final zero field. Reject incomplete or surplus streams,
out-of-range fields and invalid indices.

Use an elaboration command emitting the three existing shared Nat
constants as literal expressions. Preserve all code checks, lengths,
hashes and the public names. Apply the transformation to the final
submission after running source-based image generators. Specifically,
generators/sign_image_2752.py at 315d20a4c reads the Sign hex literal
by regular expression. It must still receive the uncompressed input.
Verify the three decoded words against the original checked build.

Run python3 -I -B docs/reduction/scripts/ReaderImageWords2752.py.
At 315d20a4c all 6522 fields round-trip including every leading
zero. There are 2709 distinct fields and 3813 repeats. The printable
stream is 21171 B with SHA256
f93e9d1551eb9b9f33bfd981653315c04fbd298c19fc21b80a4a12e8c863e933.
From 52176 hex digits subtract the stream and reserve 7005 B for
the command, quoting and integration. Model −24000 B and +4 CPU s
allowing about 0.6 ms per field, 0 μG. Confirm actual combined
source bytes, elaboration, kernel time, memory and printed axioms
before adoption. This is independent of W19.65.
