# Focused step at a nonempty bucket

This supplies the callback entry and cursor part of the
FocusedOrders2752 step at db9123ef9. Use SignLogA5BucketState2752
and SignLogA5ScanOffer2752 at d6e732d35. Neither rootScan nor
RootScan.offer takes a Paid witness. The second lane can be used
solely for the entry calculation. No second callback run is
needed for the continuation.

Take st : Reload.BucketState d c s t (p::xs) q and hash g,
place a. Additionally take HasCounts s and s.getReg .x26 = 0.
The latter holds at initial seek by SearchStart.ready.seek.twin,
but must be maintained at lower appends. Equality of the two
lanes' twin registers alone does not imply it.

Call rootScan g a st.inv st.left.caller.scan st.right.caller.scan
st.first st.second st.live obtaining u,v,scan. Apply scan.offer
to the two callers, st.drawn, the two paid equations composed
right to left, the bit equations composed via congrArg side
st.step, st.source and st.twins. This is the invocation inside
Origins.onHit with st substituted for now. Write b = atOffer d u.
It gives walk, roots and station on the first side. Then

    ∃ n, Prefix image g ownerStop s b n ∧ n ≤ 19

by scan.walk.physical followed by walk.physical. Keep the two
left StableWords. Their quiet.number fields preserve count
and their quiet.tables fields transport HasCounts by counts
twice, as in Held.move. Thus construct Ready (rootTree d) b
directly by the following seven fields.

    station.pc, station.ctrl, station.link, station.stack,
    count equality followed by st.more,
    ⟨roots.first.entry roots.inv.left, roots.second.entry roots.inv.left⟩,
    fun m hm n hn => countsAtB.1 m hm n hn

For the fifth field rewrite the goal by both number equations.
The pair field is the first projection in the proof of Roots.agree.
No OfferBase or hypothetical paired payment is necessary.
The snapshot twin word at b is u.getReg .x26 since arranged
only writes x17 and x18. By scan.out.left.regs at x26 outside
scratch this is s.getReg .x26 = 0. It contradicts the second
conjunct of Veto independently of the proposed answer.

For the continuation, given Done (rootTree d) b i z and
Resume (rootTree d) b i, use only the first restart construction
in BucketState.nextWithStep. From scan.out.off at the root get
OffCursor s u. From scan.out.next p xs rfl take the left memory
equation and rewrite cur using the root register, giving the
word32 store at 0x10105c. From scan.tail p xs rfl obtain
selected u = p+28 and the tail Chain. Convert st.live at p
and at each element of xs into Entry by st.inv.left. These are
exactly the inputs of restart together with st.left.caller,
st.left.row, scan.out.left and the two callback proofs.
The resulting Restart gives unchanged STEP, preserved x26,
the supplier position and a Chain beginning at the saved link
p+28. Its lane theorem with st.left and st.drawn.entry st.inv.left
gives the Lane and remaining Chain after reload. Include the
reload prefix **inside** the continuation invariant at i if
the next node is stated at the scan PC. For that prefix apply
Reload.walk g a to the same restart.active twice and take
physical, costing at most 19. This works when xs is empty
as well. No partner has been consumed twice.

The construction starts at a supplied occupied bucket. It still
requires the higher invariant connecting the physical inventory
and chain to the next ordered strip, preservation of table and
cache data between strips, the actual packet equation and the
lower no-twin induction. The two local prefix bounds exclude
the callback itself and are not a global budget.
