# Shared key header elimination

A query with w0 unequal to 0x80003200 and w0 modulo 2^33
unequal to 0x80003a00 cannot have a key class. The framed and
nonzero-block branches are immediate. In classifyWords these
two tests are the only paths to a key constructor. Split the
remaining branches once.

Apply the lemma to builder packets using the zero residue modulo
4096 or the byte 1. Apply it to owner packets using the excluded
residues 512 and 2560 under key_none. Finally apply it at the
constant first word 3 when excluding message indices. All three
applications need only arithmetic after the shared case split.
