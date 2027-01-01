# The physical owner terminal in S11

Use the capped W8 tree 6ec9f6fc9e. The FirstPass file is identical
on opus-h1-s11 1071c80770. Main 805ceaf00 lacks that file. Names
below identify source declarations, without a combined build.

## What follows at the ring boundary

The row in SignLogCapIssueTrace2752 needs a stronger input and a
different conclusion. AtRing and Tables do not supply the premises
of Ordered.run. That theorem *assumes* a winning list. For S11 we
can instead classify the prefix of the given successful execution
up to the first return, using no distributional assumptions. In
particular a bad list, bucket overflow or veto cannot be discarded
as unlikely.

Here is a concrete loss of information. Inspect SignMenuRoutePath,
SignMenuRoute2752 and SignLogCapLowerRows2752. Keep the witnesses
fs, old, decoded and p fixed. Changing just the low salt word of the
ring state at 0x70000 leaves the pc, cursor, Pending, parameters,
path table, counts and Saved unchanged. Fields ranges over decimal
4320…4376, 5120…5167 and 0x1900. The extra words are saved path,
two seeds, packing pads, root quotients and log. None reads that
low word. Thus even given an inhabited boundary there is no way to
recover its required salt equality by eliminating these predicates.
The third word 0x70010 **is** covered by extra via HeadTrail.pads
and is zero by ScanAt.carry.pads. The two data limbs are different.

Use the following strengthened boundary in the paying trace. Keep
the original states and proofs, so existential elimination cannot
choose a different occurrence of an equal label.

* Keep Pay's ScanAt, selectPhys and Paying with the actual answer
  a at the absolute index i. Keep the 310-step, 424-cycle decode
  from the paying state, the pick extracted from the selection, and
  the actual HT3 and lower handoffs. Keep the selected path and
  reveal data of SignLogS11Fields2752. In particular each preceding
  packed path slot has its quotient bound by path_roundtrip, and
  the lower marks and omitted words have their own bounds. Keep
  the top startup facts and actual mark. The 26−(j+1) carried by
  Ring is the Pending counter identity. It grants no extra retries.
* At decode use the two output stores of Stores.to_attached' with
  the live nonce. Carry SameSalt through HT3 and each lower body
  and handoff. SignHeadStages gives HeadFrame.salt and Handed.salt.
  To get the former frame's salt part, retain equality at just
  0x70000 and 0x70008 in every body step. Frame setup, hash scratch,
  heap writes and callback spills are disjoint from these words.
  Path writes are in the path area and reveal writes start at
  positive field indices. Use the actual store intervals including
  their last byte. The induction starts **after** the nonce stores.
  Together with the pad argument this is SaltWords at 0x69cc.
  Carry this proof alongside each Report before forgetting the
  trace. It does not follow by projecting Report.
* Carry the incoming target as the bounded carry c for layer zero,
  obtained from the actual preceding accepted draw. Preserve the
  target word on the way to the first offer. Tables means bitmap
  counts. Get the offer table from the loaded static image and
  high-memory frame, not from those counts.

## From 0x69cc to the first seek

SignLogRingPaidSearch2752.paid_search takes exactly the paid,
decode, pick, salt, startup and ring evidence for its comparison.
retryExtra unfolds to extra. Use the actual secret and message
entry and target read at this ring. Of the two charged paths in
ComparedSearch take **left.prefixRun** for S11. The one-step jump
from ownerStart belongs only to the right path. The two installed
states need not be equal. In particular the right .prepared does
not type the actual earlier HT paths.

For the physical context, take Header.of_seek on first.ready and
the transferred PathData.Table. For SavedSlots take the profile
number and row index from the decoded fields, the final HT0 cursor
from Ring.cursor (sum the preceding depths), and Stored and
ZeroPads from the retained handoffs. Apply first.storage to the
retained buffers. **Do not require Omitted here.** This predicate
zeros [0x70678,0x70d80), precisely the area including fields
69…143 where the actual upper path has already written data.
Prepared.buffers.empty is appropriate only for the isolated state.

For RingFields retain the three lane equations on copying the
guard and 44 siblings. Before copying, every projected reply is
its low 121 bits plus 2^121 times the designated limb modulo ρ.
The guarded row-45 call uses ρ = 135 and the opposite rows use
131, as in Uniform2754WorkerThreeRingTrace. Thus the strict bounds
are 135·2^121 and 131·2^121 respectively, including when a cut
selects an earlier projected value. The copy preserves all three
lanes. Apply guard_triple and sibling_triple as in SignRingEarlier,
with i = field − 4 in the second case. These are precisely the
capacities for field 1 and fields 4…47. For the physical run add the
69…133 marks from the actual HT reveals. Each is projected below
131·2^121. This gives HeadTrail.Earlier by earlier_of_copy. Keep
HeadTrail.Inputs as well. Its pads come from the blank decoded
pads, its top quotient from Carry.stored and its four nonce and
label bounds from the actual enumerated tips and the respective
limb projections. This uses the full handoffs, including the
upper reveal frame in HeadFrame. Across search retain the head
and path words by OwnerInputs and the path span. For the callback
use Done.frame at those addresses as in Context.callback. Only
on the normalized side combine RingFields with Prepared as Context.

Use SearchStart.installed and ComparedSearch.initial for the
empty inventories, limits, moduli, heads and position. AtSeek.seek
has both root registers 0x101040, mode and twins zero, radix 131.
Retain the setup stores clearing the root index, cursor and refusal
word, and loading 1150000 credits. Carry the HASH ports and position
copy across each continuation. This last preservation needs the
strengthened return premise in SignLogCapChildInsert2752. Its
x27 counterexample rules out arbitrary states satisfying just the
old Boundary and Fixed.

## Physical search on the successful trace

Fix h and follow the finite Arrived witness of PaidHalt. A
deterministic prefix from its initial state agrees instruction
by instruction up to the shorter length. Ordinary steps and valid
HASH requests cannot be its successful halt. Therefore an exhibited
prefix of those steps can be removed from the front of Arrived,
even if the initial proof gave no remaining-fuel bound. At an
ordinary branch split on the actual condition. This is induction
on the given finite trace and proves a safety statement. It does
not purport to prove termination or a probability bound.

Carry at each seek the occupied prefixes, the suspended child
and partner cursors, the current bank heads, the saved root and
ports including x27, and the physical head and path evidence
above. Instantiate the suspension argument of SignLogCapChildInsert2752
only through the next actual event. For S11 replace its comparison
with successful pure lists by the following inductive description.

1. Initially all prefixes are empty. For a tip, a nonzero cache
   flag certifies the two child pointers or the stored nonce and
   projected chain values. On a miss the code writes the contents
   before setting the flag. The quarter slots 5(2b+e)+nonce use
   indices 0…19 and the half slots 20+25b+k use 20…69 in the
   tip's own 8192-byte region. The table gives nonce < 5 and k < 25.
   Thus following either selected half into either quarter gives
   MenuLinks and Opening. Both recorded marks and the chain choices
   have the 131·2^121 projection bound. The leaf payload uses low
   120 bits and a digit below 131, giving the strict payloadBound.
   These are the leaf clauses of SignLogCapTree2752.EntryTree.
2. At an internal save the two pointers refer to already occupied
   child slots. Preserve their order and the branch equality of
   the matching tags. The stored reply uses the same 120-bit
   projection as the tips. This constructs EntryTree.join. Advance
   END only on commit. Unused scratch at END is never a live
   record. A bank append modifies the link of an existing record,
   outside its payload and child pointers. It extends the exact
   sequence for that tag by one, leaving all older EntryTree proofs
   valid. When an earlier full comparison sets a twin indicator,
   keep the actual bit. A pending full, duplicate or overflow exit
   that returns failure enters the failure case below. No global
   distinctness or successful completion of both lists is needed.
3. On a root match take the actual occupied supplier and current
   opposite bucket member. For a first scan start at the head,
   for a resume use the saved link. The scan advances to that
   member's link before calling. Orient x17 and x18 by the side
   of the supplier. The two EntryTree proofs give Selection by
   Trees.selection at the offer state (choose that very state's
   memory). This supplies Linked, MenuLinks, Siblings and Opening.
   The stored root link, stack, control, live credit, two valid
   operands and static table give Ready at the routed pc.
4. Use Ready.total in SignLogOwnerLocal2752. Status four returns
   **zero** at the patched link in at most 12257 steps. For zero
   or one use Ready.ordinary and Done.exit within 12265 steps.
   On resume the callback debits exactly one credit and preserves
   the remaining chain, including its null terminator, by the
   frame above 0x100070. Reload the current supplier and cursor,
   restore the HASH ports and position and apply induction to
   the shorter trace. The next partner is the successor of the
   consumed one. A null successor advances the outer request.
   No partner is visited twice on this resume.
5. Last credit without selection, veto, patched refusal and failed
   search return to the caller's failure branch. Follow the actual
   handler through the owner log at 0x8ce8 or rejection at 0x136c.
   The log appends the owner failure, bringing the history
   to the already saved paid count j+1. At 15 or when the next absolute index reaches the reduced
   limit the handler rejects. Otherwise it reaches the next Ready.
   Reject contradicts the successful Halt and Ready contradicts
   PaidHalt's no-cut hypothesis. This step needs the caller and
   retry frames through the branch, even on inactive successors.
   A FixedSegment accepting an unspecified closed ECALL is
   insufficient evidence for this exclusion.
6. The only remaining exit is Done.select. Keep its exact children
   and answer. At the pre-callback state use HeadTrail.sources
   with Inputs, the actual AttachedEntry, Earlier and the Opening
   from step 3. Apply SourceBounds.ranges to this reply. Now
   **SavedSlots.typed** in SignLogOwnerStored2752 takes Header,
   Done, x10 = 1, Pair, Linked, MenuLinks, Siblings and these
   Ranges. This gives Typed at the physical return. Keep the
   winning head equations and path values in its proof before
   existentially packaging Typed. They identify field 0 and the
   selected occurrences for SignLogS11Fields2752. Concatenate the
   prefixes to this return and continue with the pack trace.

This is the physical replacement for applying Prepared.typed to
the left side. For the isolated theorem, Prepared.sources
uses the zero fields to discharge the high range automatically.
Such a substitution would lose the actual HT evidence.

## How much FirstPass can be recovered

On a successful physical prefix take xs to be the list of **actual**
callback occurrences up to and including selection. Use occurrence
indices and let f return the exact reply at each index, including
repeats. The count starts at 1150000 and each continuation debits
one, so xs fits. The pad starts at zero. Until selection every
reply has status zero and resumes. A nondraw leaves pad alone.
A drawn unscreened word increases it by one and still leaves it
below 14, since otherwise the patched test exits. The last reply
is drawn and screened. By the two equivalences in SignLogCapGate2752
and the recursion of Alias29Refusal.lost, backward induction from
this last reply gives Wins at each corresponding suffix.

For Ordered take I to be the graph of the successive physical
seek or resume states with the corresponding remaining suffix and
remaining noncallback prefix lengths. The witness u is the next
routed state, i the intervening length and left the residual
noncallback length. Those instructions preserve pad and credit.
The target and query equalities are retained above. Any status
one on this list selected, hence was not vetoed. Take t and j
from the actual callback. A resume points at the next graph entry,
and the selected return has Typed by step 6. A selected return
cannot also be a resume since x10 would equal both 1 and 0x2000.
This constructs Ordered on the extracted list without assuming
anything about unvisited packets. Deriving Wins this way **after**
classifying the trace provides no estimate of its probability.

For the separate isolated first-pass estimate W8 has
SignLogCapChildSteps2752.physical_owner conditional on Good,
no overflow, ChildSteps and installation. Its selectedAt is
definitionally AtOffer, so OwnerPass.handle supplies callback at
caller p. Use the Ready-strengthened continuation described in
SignLogCapChildInsert2752 when constructing the traversal. The
old universal Arrival implication has not been established.
The right prefix length n, including the one-step jump, satisfies

    n ≤ 1 + 807293 + 32881286 = 33688580
    n + max Φ ≤ 33688580 + 621145672 = 654834252 < 700000000.

Here use Charge.prefixRun, SignLogRingClear2752.price_bound and
the three initial potentials in SignLogCapChildInsert2752.
This pays the previously outstanding installer prefix. The order
length is at most 1150000 by truncation. Thus first_pass_room
supplies the length inequality on this route. Neither Good nor
a win of that prescribed order follows from AtRing. S11 needs
neither of them.

The argument leaves the actual assembly of strengthened handoffs,
store frames, search transitions and caller exits to the machine
trace proof. It does not justify a theorem universally quantified
over a bare Ring and Tables, or replace the separate termination
proof.
