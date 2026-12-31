# What is determined before a successful return

## Two audits

**ReaderPhysicalRows2752 at e6e3dc57f, beforeOwner passes on paper.**
The logged field of OrdinaryRows in SignLogRingReadBase2752 supplies
the actual Front, Launch and StoredLog. The result field, which needs
a Retained, is unused. In Uniform2752NonceAllRows the only uses of
Params in turn are pad, head, small and count. The first two come
from Ordinary and the frame. The fifth byte in read_digits (component
one, byte index 5) gives count below 45. At 45 degree is definitionally
35 by SignRingColumns2752. These bounds give small. The last line
of RowRead.layer in SignLogRingReadRun2752 supplies precisely the
next input without Params. The induction can therefore abstract
depth and header as claimed. At row two the requested interval ends
at most at 512, so copiedLabel only uses proved cells.

The two equations generalizing signerRows need only the numerical
header, meta, portKey and the frame. The header computation starts
after the rowTag rewrite in Retained.rowHeader. The modulo reductions
for both children are covered by childFits. The equation for rowNodes
at row two reads exactly the degree-zero U value. Thus localLabels
at the common key and position suffices for the mixed label premise.
For two keys the extra U equality is still required. The conclusion
about offers is conditional on ReaderPhysicalAcross and on both
launches, cuts and equal carry. This review covers the new row
argument, not a separate audit of the whole suffix proof.

**ReaderPoolLaw2752 at 4aec33dc0, sections 7 and 8 pass conditionally.**
Use the transported link and the same live bijection for the two
counts. Template.spare has cardinality width P.block. For each live
member and key pair its split contributes the residual multiplicity
times the number of free assignments. In particular the latter never
depends on which values the local table takes. swapCells is an
involution also outside D, where the spare word survives unchanged.
The inverse to the fine count appends the specified assignment and
suffix before undoing the exchange. The product formula is valid for
a class depending on the schedule function if it factors through
the fine index. It cannot in general condition on the actual suffix.
The column count can fix the suffix because key halves remain a
separate product. This checks the finite counts conditional on the
common eligibility transport and schedule factorization.

For section 8, onList needs equality on just the first list.
mix chooses the common reference at cls none. The other case is
exactly same. This gives packet equality via allSched_tp and kth.
Apply firstTree and evalList before comparing the scans. The
resulting scan is one program on both sides, so held suffices even
if it returns none. The three root addresses then agree successively
by substitution of the preceding answer, starting at the common
defaulted pair. This comparison does not establish stability of
the owner data or of eligibility on a reduced record.

## What remains for the ticket service

The following is an interface counterexample reported by astra-w21.
Use the definitions at 16bdc0301 in ReaderInstalledPanel2752 and
Uniform2752NonceReturnChoice. Let L have the single entry
(m,(0,d),z), with z packable at that key. Then consistent holds.
Take n different from m, with the answer at msg 0 n projecting to d.
The salt selector gives 0 at n. By record at m the ticket reply at
n is some z. If opening at n is none, issue at n is none. The
equations of record impose no condition on this opening. Thus a
proof using only this interface cannot identify reply with issue
everywhere. This does not exhibit a particular installed Fits trial.

There is no such gap in Match.selected. Active supplies a kept
successful output, so SelectedAt gives both equations for that
specific message and message_eq identifies the actual digest.
In Uniform2752ReaderSource the count inequality only uses tag and
obs. The active inequality additionally needs a per-copy comparison
with the bill of a single calm service for each tag. Applying this
second inequality by identifying services everywhere would require
another proof.

Here is an exact sufficient interface for the stronger equality.
For a fixed message write ticketKey for the pair computed from f
and h, and read for the partial table after packing. Let o be the
opening and q the ticketKey. Use the generic target

~~~lean
theorem ticket_eq_issue {K V : Type} (read : K → Option V)
    (o : Option K) (q : K)
    (miss : o = none → read q = none)
    (hit : ∀ k, o = some k → read q = read k) :
    read q = o.bind read
~~~

Split on o and apply the corresponding hypothesis. Conversely,
substitution of either equation for o in the conclusion recovers
that hypothesis. In particular hit can use key equality, or
equality just after packing. The explicit miss test is necessary.
Neither hypothesis follows from the reached-output count alone.
Alternatively a proof comparing bills only along reached histories
must show that every service observation used in that comparison
is covered by its reachability premise, including grant decisions.
