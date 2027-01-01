# Normalized offer and installed success (R.5.4.3.3.7 and R.9.3.C)

On opus-g1-replay-main f758f0550e, use the following interface for the
success direction of the normalized observation. Fix an arbitrary sign
input I. For any Paid x and ReturnedOffer x v t, for any b satisfying

    LocalSeek x.p (Payment.result x .ht0).2.2 b
    Stores.Menu.High (initialState legacy2752 .sign I) b

and any true proposition U, there is an r with

    Ordered.observed x.p (physicalZeros x.sk x.h x.p) x.h b U = some r.

This statement precedes installation. The output is deterministic
because observed is an Option. For the realized snapshot supplied by
snapshotOfReturned, mixedAlignment gives equality of present and
pick with this r. The remaining proof obligation for this interface
is the tracked path in NonceMixedTrace2752, described below.

## Installed specialization

Use Carbon3ReachedPaidCells §8.4 on 34d847f253. Define offerInputs I f
by setting start to ownerStartAt I p (offerCarry t p) and higher to

    ∃ x : Paid, x.p = p ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x.

Keep one and two from f. Both new fields are defined without the
installation or the menu. In particular withCarry alone does not
suffice for arbitrary f. With f.higher constantly False, checkedNone
gives none even for a returned offer. Every inactive offered witness
would refute that version.

The installed theorem is the implication from the normalized statement
for I to PaidInactiveSuccess d (offerInputs I f) hb Q sites back inside.
The premise is exactly the observation leaf, and is open until proved.
In fact the proof works without the inactivity hypothesis.

Fix z, ok and p. Obtain the paid run x from Offered. Use attachedExpanded
and lastKeeps for the installed gate. installedCoeff gives the coefficient
condition. The chain packet is definitionally the undo packet, so
TopReplay.trueLeaf and TopReplay.scheduled apply with this same gate.
DirectGate.read uses directFixed for the paid ordered data. Substitute
the key and hash equalities of x into these four results and combine
with ReturnedOffer.cut to obtain EligiblePaid. This witnesses higher.
By offerCarry_eq the selected word has the required value even if a
different eligible run was chosen. Rewrite only the target value in
ownerStartAt_spec, keeping its machine state fixed. Apply the normalized
statement and rewrite the place, key and hash back to the installed
trial. No receipt or active menu entry is needed.

## Tracked path still required

mixedReached currently supplies good, which retains permission alone.
Use the same returned snapshot and physical endpoint as mixedReached.
A GoodAt path at its Hot set, the first exit, coverage and equal
presence give the displayed statement by GoodAt.observed and
focusedVector. Recovering GoodAt from good alone would discard the
association between each chain read and its slot. The proof must retain
that association in the traversal or establish it separately.
