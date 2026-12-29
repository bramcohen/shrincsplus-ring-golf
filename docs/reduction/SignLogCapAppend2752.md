# Installing a fresh root child record

At the append call the register pair encodes the new child label.
Freshness and the post-insertion bucket bound imply acceptance by the
indexed helper. Thus a scan of the current side can neither set a
twin flag nor take the full-bucket exit at this insertion. Its one
write links the old terminal slot to the fresh record. The helper
saves the parent in x9 and may modify x16 through x19. The call
itself changes x1.

The six sites share the same helper slice. A call and the helper
together take at most 2568 steps. On acceptance the next PC is
48 bytes after the call. The check verifies the six signed jump
displacements and identifies the return instruction.
