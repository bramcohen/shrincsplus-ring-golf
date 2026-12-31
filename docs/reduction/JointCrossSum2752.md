# Passing from local pairs to rawFee (6.2.2.13)

Fix den, a matrix input M, folded entrance n, exit h and tag m.
For a list of indexed entries define localFee to select first
coordinate n and apply fees den h m to the second coordinates.
Let C and T map a core and tail row respectively to the physical
pair charged to this key. Choose them independently of which
element of the needs set is considered. They may be zero.

For a valid key assume for each core row r in M.core and each
tail row t in M.tail that

    Fits (C r) (localFee den n h m (coreParts mk M r))
    Fits (T t) (localFee den n h m (tailParts mk M cap t)).

Here cap is the slot maximum product from Gather.parts. Assume
each p in S lies below the componentwise sum of C over M.core
plus T over M.tail. Then Cross S (rawFee den h m M n). For an
invalid key use only that each p in S lies below (0,0).

Proof. Selection distributes over append. Induct on the first
entry list to show fees on append equals plus of the fees, using
plus associativity. Add two Fits proofs by adding their left,
right and total inequalities, respectively. Thus induction on
the original lists gives Fits of the sum against the fee for
the flatMap, retaining duplicates. Add the two lists and expand
Gather.parts. Both components of a crossed pair lie below this
same sum by the two independent bounds. Apply fitsBelow. In
particular the true tail pair may split the allowance differently
on different rows but a fixed row is paid only once. This rule
does not permit separate full-tail payments for two different
members of S.
