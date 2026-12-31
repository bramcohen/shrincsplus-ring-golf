# Isolated HT2 entry and deterministic head-frame statements

## SignLogA5TopEntry2752 at 8909ebd822

Verified with Entry and the stated alternative on p. No independent
startup assumption is needed. I used the shared boot and segment
interfaces at a8d359b9f1 for dependencies outside the A5 branch.

Paid.returned.boot supplies the frame, including path, and the time
bound with the extra 33 steps already counted. Apply startup_eq_first
using the frame's pc, state, counter and paid. On either SavedPath
region the address exceeds 4160. Thus first_mem and Data.transfer
give Data x.tree x.v. The normalized payment stores are below both
regions and the regions satisfy Unwritten. Use paid_decode.1 with
attached_frame' to transfer again. For HT2, start is definitionally
the decoded state, with no install depending on y. Use Data.children
and Data.table.top, synthetic.row and synthetic.cursor, the finite
row bound, stack base and paid_decode.2 for the walk.

In code indices relative to 0x1000 the stop PCs 0x1d68, 0x142c and
0x136c are 858, 267 and 219. The two WalkCode intervals are [722,802)
and [327,345). Set those three stop entries to zero without changing
the list length. For a successful fetch, the PC is aligned and at
least 0x1000. Its code lookup must be present and cannot be at a
modified index since decodeInstruction of zero fails. Hence the PC
is outside stop and the original lookup has the same instruction.
Induction on Steps transports each fetch, ordinaryStep and cycle
charge. Use the non-stop proof only at each step source, leaving the
final PC unrestricted in the induction. This gives Prefix for every
f and Steps at the very same n,c,t. ordinaryTrace now gives [].
Both bounds n ≤ 5523 and c ≤ 5634 survive unchanged.

Output.index and Entry.treeWord meet at the decoded word 4320 shifted
by 28. Output.frame applies at 16 and 24, giving the seed equality by
Entry.seed. Output.pc, link, base and pad are the other SameCall fields.
Only treeWord needs the restriction on p in this last comparison.

## SignLogHeadFrame2752 implementation at 74cc93efb2

Statement fidelity verified against the plan and SignLogHeadFrameReview2752.
RuleSeek.HeadFrame in the Logical namespace uses the full interval
0xb1000 ≤ q and q+8 ≤ 0xc0000 with alignment modulo eight. Its saved
projection includes 0xb2000, 0xb2008 and 0xb2010. HeadDet places this
predicate inside the same existential as the endpoint, exact prefix,
trace and ledger bound. head_step uses the original Books and offer
hypotheses, RealS and the live phase, with no extra separation premise.

The seven strengthened rules feed head_step. HeadDet.forget drops only
the frame. headPhases adds the frame from the fixed starting machine
to RealS and composes at the returned endpoint. The old transition,
queries and spent projections are unchanged. search_det_head retains
first stop, Outcome, Inv, exact trail, frame and length inequality
together. It takes only Books, AtSeek, the initial Inv and Shape none.
It makes no claim about callback execution or arbitrary PC-only runs.

As a source check I compared the whitespace-normalized headers of the
176 existing column-one theorem declarations in the ten edited Lean
files against 3015b148f and found no differences. This textual check
and statement audit are independent of kernel validation.
