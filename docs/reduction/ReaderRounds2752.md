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
