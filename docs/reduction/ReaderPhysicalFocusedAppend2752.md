# Ordered refinement of indexed append

In SignLogA5Indexed2752 use the body of Context.indexed up to
the call of next. This refinement is independent of the payment
continuation. Assume the inputs to childPair at the actual
hash and place, including the needed matched rows, room,
heads and draw. The prefix ends after the save. Use the ordered
directory on the left as in ReaderPhysicalFocusedStart2752.
For paired execution retain the right chain for the **same**
items and ends. It suffices to keep on each child

    table : Buckets s t (cells (headPtr s j)) items ends
    live : ∀ i, ∀ z ∈ items i, At A c j z
    labels : ∀ i, List.Forall₂ (Bucket.Record s) (items i)
      (Bucket.group tag i Y)

where Y is the produced prefix. The paired table gives apart
and both chain fields. It and labels give Bucket.Directory by
taking the left chains. Induct on each Forall₂ and use mem_filter
to obtain Keyed via the first limb. These witnesses imply
A5.Directory. Retain the actual lists when passing to headWrite,
since existential elimination after forgetting labels would lose
the relation to Y.

## Staged acceptance

Use s,t now for the post-childPair states, a for the actual
answer, p = s.getReg .x8 and j for the inserting child. Take
lo = a.extractLsb' 0 64 and hi = TopHash.high a. Define X by

    X.val = lo.toNat + 2^64 * hi.toNat.

The two word bounds give X.val < 2^128. Taking the remainder
and quotient by 2^64 yields lo and hi after BitVec.ofNat.
In particular use the computed high word, including its digit.
Require that Y ++ [X] is a prefix of the successful raw child
label list F. The model-to-machine label equation belongs at
this premise. Fresh.low and highWord on st.left.fresh yield
Bucket.Encodes X (s.getReg .x13) (s.getReg .x15), since oldNext
preserves those registers. Fresh.record, loMem and hiMem give
Bucket.Record s p X. Also tag X = childTag a by the low limb.

Assume F.Nodup and (Bucket.group tag i F).length ≤ 256 for
all i, as obtained on the successful no-overflow branch.
Nodup of the displayed prefix gives X ∉ Y. Write F as that
prefix appended to a suffix. Filtering over append gives the
same bound on the prefix. Apply Bucket.Directory.accept at
childTag a, with this bound and the register equation. This
is exactly Accept s (items (childTag a)) 256 in Context.indexed.
The test is strict on the **old** length. A final count of
256 is allowed.

## Save and label transport

Invoke yes with that proof, then Staged.accepted with the
retained table. Use the physical projections of the three walks
of lengths bounded by 42, 2568 and 3. The resulting prefix
has length at most 2613. The saved left row preserves x26 by
IndexedRow.twins. For the continuation keep the returned
IndexedPair and additionally the following witnesses.

* For the inserted child take changed and its displayed items
  and ends. The live proof is the first branch of Directory.insert.
  Old members use At.more and p uses index c j via entry.addr
  and lay.address. For the opposite child take the unchanged
  lists and ends from space.opposite in the second branch
  with its old table. Apply the moveTable argument of
  Directory.afterSave to these particular tables.
* For every pointer in those post-insertion lists, use the
  corresponding At proof for C = bump c j 1 and obtain address
  w (A k+32*i). The two equalities from staged s to committed
  memory follow directly from f.link.written.full in the proof
  of Staged.accepted at offsets 0 **and 8**, using the same
  sound.book.left.span and term.clear. Rewrite w (b+8) as
  w b + 8 by BitVec.ofNat_add. No claim that the entire record
  was untouched is needed, since a terminal link can change.
* On the inserted child rewrite group_snoc and split on the
  tag. At equality append the singleton Record s p X to the old
  Forall₂ by induction. At inequality keep the old relation.
  On the opposite child keep every relation. Apply the two
  memory equalities pointwise using post-insertion liveness.
  This also supplies the separate supplier Record for the new
  child at p = w (A j+32*c j).

To carry the old witnesses across childPair itself, apply the
Directory.pending proof to the given lists using moveTable,
then use the keep calculation of Sound.pending using Pending.prior in
SignLogA5ChildKeep2752 at offsets 0 and 8 on each old live
address. This is prior to changing the counts. At initialization
empty chains and empty Forall₂ suffice. The result here covers
the indexed insertion. Establishing the successful lower
productions in sequence and transporting the invariant across
the other kinds of lower transitions are separate obligations.
