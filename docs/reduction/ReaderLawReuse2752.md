# Share arithmetic groups between trees

W19.22 is an incremental option on W19.20 at b24ab5a60.
The comparable baseline is 1949090 B of sparse encoded leaves,
including the padding at each leaf. Only use this option when
the 14 retained arithmetic trees survive together, outside S.

## Algorithm and invariant

Visit t0 through t13 in numerical order and the leaves in
textual order. Share one array of nonempty groups across the
trees, initially empty. Within each decoded byte stream keep
tag zero unchanged. For a new nonempty pair (width, W19.20
group bytes), retain tag one and its payload and append the
pair. Otherwise encode its zero-based array index i as the two
bytes of 512+i, most significant first. Reject overflow beyond
65535. The reader only needs an array, with no reverse lookup.
After H groups skip the verified zero padding of that leaf.

Induct over the visited groups. The reader array equals the
sequence of first occurrences of nonempty pairs so far, and
the expanded prefix matches the original group stream. Tag zero
preserves both claims. Tag one copies a full group, whose size
is 13 plus the sum of the 16 length nibbles, and extends both
arrays by the same pair. A tag t at least two followed by b
selects 256(t−2)+b, which recovers the earlier index by division
with remainder. By the invariant this points to the same width
and exact bytes. Neither array changes. Thus each completed leaf
recovers its original bytes after canonical padding. Apply the
W19.20 argument to recover the entire lookup function. Keep
the independent validity checks on the resulting numerals.

Use a single elaborator command to emit the original defs, or
decode once before generating the file declarations in batches.
Do not replay the prefix on each lookup. For direct reification
the array may store the single decoded group integer with its
width, since its placement shift is determined by the current
leaf and group number. Keep the array local to elaboration.

## Price and test

Run scripts/ReaderLawReuse2752.py. The pilot restored all 2697
encoded leaves byte for byte and checked their exact integers.
There were 23791 first occurrences and 6721 references among
30512 nonempty groups. Encoded bytes fell to 1545655, saving
403435 B gross. The LF-delimited payload SHA256 is
f8fbac8190db744684e3d66eeb3b7abd1e6a5d6bfe9ea6fae954e7de38c9ebe2.

Allow 23435 B for extra decoder and command framing, leaving
380000 B incremental savings. Budget an extra 45 CPU seconds
(about 1.5 ms per nonempty group) pending measurement of both
time and peak memory for the shared generation step. Risk is
high due to elaborator batching. Reverting this layer preserves
the independent W19.20 option if peak memory dominates. No
credit against eliminated tables or the initial two-root set.
