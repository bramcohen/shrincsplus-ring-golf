# Frame for append links and owner trees

An append writes four bytes at a head or at offset 28 in an existing
record. The second write shares its doubleword with the label. The
payload and packed children needed by the owner path occupy offsets
0, 8 and 16. The opening only needs low selectors, the menu region,
the high mark bank and the final entry's child word.

Supply a set of allocated record starts. For each tree certify that the
root is in that set and that each nonleaf stores pointers to two trees
in the same set. Agreement at the first three words then transports
the certificate and the path bounds by induction on the height. No
condition is imposed on the fourth word. Disjointness of the allocated
record intervals suffices for an append at any old tail.
