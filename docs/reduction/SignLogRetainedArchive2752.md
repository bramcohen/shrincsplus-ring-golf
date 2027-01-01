# Write history of the deterministic lower traversal

The ledger rule matchInv accepts arbitrary replies. It cannot enforce a
statement identifying the written limbs with h on the pair packet. For
example choose h constantly zero and feed matchInv a reply of one. The
inserted low word is one. Use Traverse.succ, where the reply is fixed,
and RealS at each phase instead.

Erase only the final link field of a logical Rec, retaining the tag,
both pointers and both value limbs. Say that a slot occurs at (j,k)
with that erased record when k is in bounds in frame j and the kth
record has that erasure. Write Extends H K if each occurrence in H
also occurs in K. The birth of a slot in the current heap K is one of

* A tip at an earlier heap H with active j and old occupancy k, the
  reply tipAnswerH on the given inputs and h, with the exact logical
  tip record including tag and nonce and evidence TipAt.
* A pair at such an H with MatchAt for indices u and v, equal tags of
  the left and right operands, and the exact pairRec with reply
  h (pairQuery l I H u v). Retain Extends H K, so the two child indices
  and their immutable contents can also be read directly in K.

Archive l I h K requires a birth for every occupied slot. Pending c adds
the operand tag equality when the phase is matched. The induction is

    theorem stepArchive (real : RealS l I Offer Inv c s)
        (old : Archive l I h c.H) (wait : Pending c) :
        Archive l I h (succ l I h c).H ∧ Pending (succ l I h c)

For tip, deep match and fresh root-child append the record update has
one form. Optionally set an old link or flag, then append. At any
index below the old length, setting a different index keeps the record
and setting that index changes only its link. At the old length the
appended record has exactly the required birth. These facts give
extension, so all earlier births persist by transitivity. Refusal
leaves the heap unchanged.

Seek, pop, cursor and advance leave every record in place. A matched
phase arises only from a row hit. firstHit_some yields the partner tag
equal to the supplier tag. For even STEP the supplier is the left frame
at STEP/2 and for odd STEP it is the right frame there. hitLeft and
hitRight put those indices in the required order. Restating the cursor
leaves both slots and their tags unchanged.

Start with empty frames, or an archive at a resumed seek. Induct through
the iterates of succ, using the deterministic phase theorem to retain
RealS for the next step. A stopped phase stutters. This gives the archive
at the same heap as search_det for any stopping index, including a root
offer. The initial archive at a resumed seek must be carried across the
intervening callback separately.
