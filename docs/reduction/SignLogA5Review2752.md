# Independent review of A5 through Front

I compared the Launch, Bank, Front, Lower, Returns, Permit (including
Canon and Issues), Marks, Leaf, Groups and Triples notes with the Lean
declarations at 8c3dc0150b. The reviewed files are unchanged at
a1995d58e2. I used traversal 2a90ec48e for the underlying interfaces.
The A5 tip alone lacks imports including SignLogIndexedBootPaths2752.
Conversely the new AskedRun and turn_queries live in the A5 version
of Uniform2752JoinLeafDetChain. Integrating these proofs requires both
sets of files. This is a paper and source review without a build.

The displayed implications check out. Two independent producer
obligations remain at the top. There is also a qualification to the
Launch counterexample and a distinction between the three traces
used in Returns.

## Launch and the boot handoff

Changing leaf metadata can change earlier pointers **if slots alias**.
For example put both roots at A=0x80000 and both halves of the word
at A+16 equal to A. Every source is A by induction. Replacing the
low half by 5 at the source of leaf 412 now changes the source of
index 4. Chosen.bounds contains no disjointness clause.

Here is a witness avoiding that qualification. Put p(i)=0x80000+32(i−2)
for 2≤i<824, x17=p(2), x18=p(3). At p(i)+16 for 2≤i<412 store
p(2i)+2^32 p(2i+1). Put 5 at p(412)+16. By induction the source of
every index is p(i), so the aligned 24-byte Source requirement holds
throughout while TopBounds.nonce fails. This only refutes derivation
from the bounds projection. Returned.trace constrains the actual tree.

Conversely Roots gives Original at 2 and 3. The parent of every index
4…823 lies in 2…411, excluding Original.low there. Project .up by
parity. At 412…823 only .low is possible. SourceLabel.read concatenates
the two full words, so its numeric bound gives the sibling inequality
without assuming the high limb is zero. The implemented TopBounds
requires the latter only at HT3.sibling r 0. Adjacent leaves stay in
range since both endpoints are even.

ScanAt.attached uses 26−(j+1) in AttachedEntry even though Active
requires j<15. The former agrees with Paid.k. Add the 310 instructions
and 424 cycles to ht3_run's 5523 and 5634, giving 5833 and 6058.
Saved.leaf, low and high transport the two bounds to the decoded
state. The two opposite quotient possibilities read 5008/5016 and
5024/5032, both covered by decode_pack. The projection through
boundsFromReturnedRoots, boundsFromReturned and launchFromBoot has
the stated direction. No lemma in this chain proves returnedRootsGoal
or topBoundsGoal unconditionally.

## Bank

The top widths are 42 followed by 21 widths of 43. Their sum is
945, and 412·945=389340. The two disjoint byte ranges are
[0x830000,0xe20dc0) and [0xe40000,0xfbc370). Both fit inside the
gap in LowerCall.Safe, below Carry.high. Consequently Preserved alone
cannot transport TopBank. Retained.Kept suffices at the same index.
A producer must still connect the initial bank to old across retries,
then to the actual report through payment, decode, walk and search.

At leaf zero the first index is 41 minus the digit with natural
subtraction, always between 0 and 41. Repeating the 32-bit value 2
in both halves of 21 words forces the high limb to 2 independent of
the digit. At another leaf use 42 consecutive four-byte stores from
high (945·leaf), which may start in the upper half. The resulting
integer is at least 2·2^128 = 256·2^121. Written at 0x70a80 puts
the same high limb at 0x70a90. Thus badHandoff excludes even another
existential stage ending at this z. Neither badFirst nor badHandoff
exhibits a Paid execution. The launch bounds cover distinct data.

## Front, Lower and Returns

The three reveal lengths plus advance are 563+4, 342+4, 358+1.
The first two become incoming costs for HT1 and HT0. The last
belongs to Front. The report budgets 721000000, 698000000 and
674000000 plus incoming 0, 567 and 346 give exactly A5.allowance.
The reserve inside ProductAt is Retry.allowance at the actual
position, 684·depth+682. It also covers the four-step miss.

On selection the report's cursor and the bounded Picked witness
supply the same Inputs. cut_framed reaches the reveal. The subsequent
mark stores and pad update preserve both the path interval and
count cells, allowing HasCounts to be pulled back from the next
call. TreePath.result identifies the stopped state at reveal. The
following call has the same target by Handoff and Output. On zero,
stopped_zero keeps memory and Prefix.finish identifies the miss.
These are conditional on ProductAt for the actual Entry.

Returns.Aligned on success uses the base place for both base fields,
and the projected chosen place with the full x.p path for the other
Selected. The direction of SameCells is correct by Selected.cells,
which gives the reverse comparison for every physical Picked witness.
Thus same_target applies even if the witness supplied by Report.selected
differs from the one carrying sourceBounds. The two **model** traces
use qs. There is no physical TracePrefix with qs among the premises of
productOfReturns, and none is required by MatchReport. Its membership
part follows from the two Selected.finish lists. Read the note's
opening sentence about sharing qs at the physical cut as a possible
producer strategy only. On zero, base_zero and the quiet four-step
suffix suffice. On either branch an ordinary run to a stop proves
empty calls at every residual fuel, so finishQuiet may use a separate
stopped prefix to obtain the endpoint.

For Front, history constructs one Prior using the same three stage
witnesses. The two salt exponents agree by truncated subtraction.
The third salt word follows from Blank. The isolated instruction at
0x20ac adds 0x4920 and issues no query. Only that side pays the jump.
Each ComparedSearch side separately costs at most 807293+32881286
=33688579. InputStorage includes the count range via Storage but
excludes 16, 24 and 0x58200. The prepared field types the isolated
side. Front does not assert preservation of the log or cleanliness
of either entire owner run.

## Permit, Canon and Issues

At residual fuel zero TracePrefix fixes its list to Canon.L and
Prefix fixes its endpoint to Canon.E. Conversely calls_split at
e and k recovers the quantified trace equality. Splitting the
canonical list at e proves the bound restriction. At one instruction
only a valid mode-zero ECALL outside the cut contributes a singleton.
Splitting at i and then one proves necessity, and appending the last
instruction proves sufficiency. At an endpoint the cut or mode-one
exit gives an empty residual list for all fuel including zero.
goodLoop decreases rank even on a zero-length edge, with the budget
hypothesis justifying subtraction. These are the stated implications
and require no identification of instruction count with query count.

## Marks, Leaf, Groups and Triples

AskedRun records singleton inputs before the reply. In turn_queries
the two header states agree on packets, including the folded case
using earlier endpoints. The shifts 33 and 40 leave the low twelve
header bits unchanged. PacketExit supplies zeros there and x30 is
preserved. Thus the common singleton is permitted on both runs.
Relinking transfers the same input and concatenation order.

For TracePrefix from a common start, specialize each residual fuel
to the other length. Equal initial list lengths permit taking that
many entries of the common concatenation. Logged.complete uses this
only with a full Exact witness and matching block count. It does
not equate endpoints of different length prefixes. Each chain uses
rounds calls, each leaf rounds·chains, each batch that product times
size−j. The chain and batch inductions preserve the same order even
when step counts differ.

The Groups implementation recurses on the last argument with j an
explicit argument of the equations. This has the displayed type
and recursion, including the increment j+1. There are size+1 PRF
calls, at most 13. The low header byte is one. Setup and conversion
are covered by complete using the exact count. The entry link reset
is undone at the initial PC before comparing to installed traces.

For Triples both builder prefixes include four ordinary instructions.
Only live f and k<9 are compared. For 512 and 992 leaves there are
43 and 83 groups, respectively, both with eight final leaves.
Writing f=12g+i gives i<size l g even in that last group. The
nine-word intervals end at 0x89000 and 0x91700 respectively.
Stored.word moves the agreement from the group exits to the very
builder exits used for the traces. Batch.bits bounds words 2,5,8.
Taking the first exit's memory as the total function I.triple avoids
any demand on unused indices.
