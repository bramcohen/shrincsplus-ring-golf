# R1 lower calls across two hashes

For HT2, HT1 and HT0 use the physical seek and callback witnesses in
SignLogLowerReturnLoop2752. Retain one extra derivation alongside
FinishRun. This avoids treating a return to resultPC as an endpoint
of TargetStages.stop, which is a later cut.

At a root seek the common data are layer l, logical Inputs I, heap H
and Side on the two machines. Initially H is empty, I consists of the
tree number and the triples, and Side asks for the parent digit, shifted
position, target, pad and remaining credits. The first two are fixed
by the address. The target is c, pad starts at zero and installation
sets the credits. No equality of the entire position or old list
storage is needed.

A round from (H,s) records a first stopped search from (H,seek,L₀)
with final heap G, ordered trail xs and preserved Side fields. If
G.active differs from one, the round appends no requests and returns
failure. Otherwise retain the RootHit and RootAction, append the one
offer query and classify the resulting machine v by turn G v. This
is done none for zero, done (some G) for one, and more for resume.
A completed derivation consists of a terminal round or a more round
followed by a derivation from (G,v), concatenating the traces.

Existence follows by the same induction on slots as together.
Use commonSeek and SeekStop.realize. On a miss use SearchSpan.fail.
On a hit use rootAction and pairedTurn against itself. Finish with
SearchSpan.finish or use SearchSpan.repeatAt and RepeatAt.append.
The latter case has strictly fewer slots. These constructors give
the actual image prefix and TracePrefix with its budget and the
tagged physical result, including the occupied heap view on success.
The installer has empty trace, so prefixing it preserves the list.

For two derivations assume equality of answers on requests in both
lists. Restrict to the first two search trails and use two_hash.
Thus G and xs coincide. The two search frames preserve Side, by
applying the saved-word argument of StepFrame.side with independent
hashes. A miss is simultaneous. On a hit query_eq gives equal offer
packets. This packet belongs to both full traces, so the answers
coincide. Transport the second CallbackResult along that answer
equality and use sameCallback. The heap fixes the veto via RootHit
and each RootAction.same. Consequently both turns are the same,
and on more the resumed states satisfy Side. Restrict the agreement
to the two suffixes and induct. This gives equal ordered traces and
equal final tags. The FinishAt components now give equal x10, and
Won.shared at every requested path gives one selected pair array,
equal registers and equal child links and opposite words. In
particular the opposite tip values coincide pointwise. The argument
also gives disjoint success and failure cylinders, since a common
completion would force equal return words.

## Entry interface

Index a completion from the post-builder state by the pre-builder
caller and I. Include the actual silent setup prefix, its SeekEntry
and the completed rounds at the seek. For paid Entry witnesses,
callbackDigit and callbackUpper applied to SeekEntry.frame read the
digit and shifted parent at the seek. Equality of addr (judgeIndex l)
is equality of the last coordinate, suffix or branch, respectively.
Projection gives equality of both readings and also of treeNumber.
Read c by readTarget in the physical caller. Transport that word by the
frame and the zero pads by SeekEntry.pad. SeekEntry.credit equates the
low counts. This proves Side without an assumption on the cursor.

Only the in-range triples need agree. For paired post-builder states
choose I.tree from the first builder's saved tree and I.triple from
its source words. The other builder saved the same tree by physicalTree
and address equality. By input agreement it realizes the same I on
all leaves and all nine words per leaf. The two upper-bit bounds
for Shared can equally use the first builder's flag proof, since both
are statements about I alone. Thus both installations may use this I
without constraining memory outside the array.

To compare independently constructed witnesses, choose the same padding
convention in each call. Define liveInputs l t to read the saved tree
and the in-range source words of the post-builder state t, with value
zero off the rectangle f < leaves l, k < 9. Equality of the functional
inputs then follows by extensionality. This changes no physical word.

## Installed lower witness

For a fixed paid Entry x d w l i u s, use x.h in both the builder and
the search. Index InstalledLower by x, l, s, the post-builder t, the list
qs of search requests and the return v. Require a Builder x.h l s t xs
for some list xs and a LowerCompletion l x.h s t qs v. Entry.req fixes
the three arguments pc, base and link of buildOne. Its builder gives t
and xs, then Entry.completeLower supplies qs,v without a second launch
or any compatibility assumption on the hashes.

Builder.path and LowerCompletion.physical compose at t with the same
cut. Their ordered list is xs ++ qs. Keep the split because two equal
live triple arrays do not require matching builder requests. Projecting
two such witnesses into lowerRoundDeterminism therefore needs agreement
only on the intersection of the two suffixes. Its SameReturn gives
the low and high words at the sibling for every path via SameCells.lo
and SameCells.hi, hence also the same 128-bit value by concatenation.
