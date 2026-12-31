# Review of the HT3 scan cylinder

ReaderTopCylinder2752 at 49bb6e08d4 passes for a fixed triple
list with the stated placement and agreement obligations. I checked
the boundary in Top2752Scan and Top2752Recovery, the classification
in Uniform2752PacketClassifier, and the use of the successful
selected trees in ReaderUpperAcross2752 §§6–8.

## The precise restriction

The unrestricted ScanQueries.join has a counterexample. At j=1,
log2 j is zero, so the two indices are 0 and 8. Two zero children
give high mask zero. The first word is
2·2^8 + 3·2^12 + 8·2^28 = 0x80003200, classified pkMerge.
The restriction applies to calls of joinQuery only. Excluding all
operations at index one would remove the root selection itself.

The following is a sufficient first-pass invariant for arbitrary
input states.

    ∀ f j, 2 ≤ j → ∀ s, QAll inTop (nextP T (shape f j) s).

For tips reduce the first index modulo 4096 and the step modulo
128. These replacements preserve every query word, since only
packHdr0 sees those arguments. Thus classify_circuit applies even
on an arbitrary tip list. For a join the successor shape branch
gives j<412. Now 1≤log2 j, so the second index is at most seven
and the exceptional header cannot occur. The first index is at
most j and the two-node mask is below eight. Both recursive child
indices satisfy the invariant. The fill lemma requires only the
two continuation hypotheses and issues no join on its own.
In particular at the root use the invariant at fuel nine with
indices two and three. The parent fill at one is legal.

On recovery batchDown at n+1 visits n+2, so in the 822 calls the
indices decrease from 823 to 2. batchNode uses tips at 412 and
above. Both moreB and useB keep j fixed through their recursions,
so all occurrences of askB have 2≤j<412. The final pairsB at
one and pickH use no oracle. QAll therefore covers both results
of firstPass and every recovery branch. No unreachable-state
assumption on the child lists was used.

## Gluing adaptive reads

Let A=fullPass (scanInput t), X=calls h A and Y=calls k A.
The footprint inclusion and QAll put each query of X or Y in
inTop. Bank.included uses just the first projection zero, so hb
puts the query in D. Its topPacket proof supplies the remaining
subtype field. At any common query, evaluation of the two read
maps at this cell and compatibility give h q = k q.

Take g q equal to h q on X and k q elsewhere. Then g agrees
with h on X and k on Y. For any computation and any h,g,
agreement on the calls under h preserves both result and ordered
call list. At query_bind the head belongs to the list, so the
reply selects one common continuation. Restrict agreement to
the tail and apply induction there. The pure case has an empty
list. This proof allows duplicate queries. Applying it twice
gives X=Y and equality of the full results. Both read functions
now have the same support, and agree there by compatibility.
This argument never assumes agreement on the union in advance.

## Output and coverage

Keep the two trees returned by fullPass. The narrowed root words
alone cannot identify child pointers. Use answer_root on one
launch and the two inputLeaves equalities to supply the identical
successful Tree pair to selectedTop for both launches. For each
index 2≤i<824 compare the corresponding subtree, starting at
2 and 3 and then taking the indicated child of floor(i/2).
The parent lies below 412 and cannot be a leaf. The saved path
comparison through each launch's own boot frame transfers its
two words into the respective decoded state. This works before
specializing to any row. In particular each sibling at depth
zero is in the interval by sibling_bounds. Equality of both
words gives equality of every label, with no equality of places
needed.

Two 64-bit words give a value below 2^128, so these labels form
an Opp 3. The actual partial read matches v on its support.
select_of_success uses the common-output property above. Reducing
the selected label modulo 55304 is exact in the machine word.
This proves the desired carry for the actual place. To use tau
one still needs the projections at the actual last calls of
chains 19–21, step 41, for all 412 leaves. The recursive chain
returns the final node as its last element. Neither membership
in the fixed set alone nor compatibility of the scan reads
supplies the dynamic chain placement. The proof addresses only
the fixed-input successful scan.
