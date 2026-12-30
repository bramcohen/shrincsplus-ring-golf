# From writes and comparisons to local path equations

Let a retained pair write at header H, tree T, ordered children p and
output X mean a pair of machine states before and after the write, with
TopHash.header equal to H, memory 0x2008 equal to T, callbackPair equal
to p, a Matched.Record for the actual OwnerMatched.request reply under
some modulus, and X the concatenation at the written slot. Only the
contents need survive. The destination can subsequently be relocated.

    theorem pairParent (wr : PairWriteAt h H T p X) :
        X = PathMerge.parent (h (TopHash.packet (mergeWords H T p)))

Here mergeWords gives H,T, the low and high halves of each child in
order, and zero afterwards. By word extensionality the packet is exactly
the signer request. Record.lo and Record.hi give the verifier parent
after commuting the two disjoint fields in the high word. For a circuit
with no step and two zero-extended 128-bit children, use H equal to the
40-bit circuit header widened to 64, and T equal to the index word.
Both high bits vanish. For a tree fold use the kind OR the shifted next
index OR the shifted height, exactly the first word of PathFold.words.
These two specializations cover the first tree parent, the owner path
and the remaining tree parents.

For each compared pair take the actual common comparison label b.
A stored record under modulus M has label equal to the reply modulo
2^120 then modulo M. Its packed value has the same residue since
parent_value adds a multiple of 2^120. A cached owner leaf has the
same conclusion by Root.first and Root.second and the label equation
of the subsequent store. Thus equality of stored comparison labels
implies the low residue equation, including after copying. A modulus
of one needs no comparison evidence. Use the physical sibling's
128-bit bound to pass from its packed value to its natural reading.

Finally Rows.labels and RootWords.labels_fit yield the two Fits facts
by substitution, even for an untouched mark at digit zero.

The write lemmas consume evidence of the actual write and the values
read at its input. They do not prove that an arbitrary pair of memory
words arose by a matching write. Preservation of that evidence through
each traversal is a separate invariant.
