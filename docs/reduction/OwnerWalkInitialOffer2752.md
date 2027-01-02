# Initial LiveAt and nonempty atOffer at 96227071a8

Use the actual Account, At and OK in WalkLive, not an auxiliary
history of successful rows. Exact constants by definition and arithmetic.
Paper derivation for the assembly owner. Machine frame transports below
remain to be checked in Lean.

## Initial witness

Fix Source and st : Start with endpoint t₀. Take Account.empty and
Cut.rootFresh 0. Destructure st.installed as v,pc,sp,link,pos,ready,run.
Use Account.valid_empty, Store.start ready pc run, and for rows 2 and 3
take empty heads using the cleared head words and zero row lengths.
Frozen is reflexive. For emptyCache introduce key and active FIRST.
By st.search.ready.fields at 4376 and the Ring height, active reduces
to owner < (height p).count. Use (tip_inputs st.search).2.2 at that
owner. By Key.addr_nat the offset in the 128-slot slice is
5*(2*b+e)+n < 20 or 20+25*b+k < 70. This gives the needed flag zero.
Do not rely on the carbon note's inference that untouched slices
are zero. At height four owner 16 is inactive and a previously set
flag there would survive a clear restricted to owners below 16.

Take ready.childReady sp pos and ready.seek.ctrl, root, pass.
Use ownerTree_seek, the initial node and zero root control for
RootFresh. For each internal r ≥ 2 take the left summand of Rest
with step zero. Extract both control halves from the cleared word
at framePtr r + 24. Lengths and swept reduce to zero, also giving
the root Lengths. For Retained take st.retry, the installed link
via ownerTree_link, Header.of_seek with the source path table,
the Ring row and path transported by the saved fields and storage,
the source offer table on its preserved range, and reflexive pos.
For pad use st.search.tree and Dispatched.tree's pre-install zero
at 0x18f8 followed by Ready.frame. Installation alone omits that zero.

With the installed count 1150000 and pad zero, usage is
(0,0,0,0,0,1150000,0). The first three OK fields reduce to the
budget projections. Subtracting phi from budget.ordinary leaves
64*(slotsF H - H) since rootFresh reserves 64*H and the slot
coefficient changes from 764 to 700. Check H ≤ slotsF H at 4,5,6.

## Nonzero count

With the names in WalkEdgeOffer, apply paid_edge with live = LiveAt
at the same t₀, ret.retry, ownerTree_link p, offer.stack, offer.ctrl,
ret.link, cut.2.1, offer_pair phys cut, ret.offers, more, ret.padLt,
ok.2.2.1 and offer_room ok. Its selected continuation is

    fun t done _ back _ => offer_selected phys ret cut done back

paid_edge handles all terminal nonselection branches internally.
For its resume continuation retain a, step, xs and e and choose
Cut.rootPending step xs e. Use the supplied retry and pad bound.
Project Done.snapshot through regs for x4,x6,x7,x27. In particular
x27 remains **131**, not 0x57f00 as claimed in carbon Cut 8a:
OfferRegs.radix and the seventh Snapshot component force 131.
The zero pass reduces Resume.pc to seek. Done.base, Resume.ctrl,
hash, src, len and dst restore the other registers.

Use Done.frame on 0x100008 and 4320 together with offer.posSave
and ret.pos. Resume.pos then gives the packet position at 0x2008.
Use Header.callback and Done.table for the two structured fields.
Transport link, row and path by frame. Reuse physical.valid and
Lengths unchanged. Apply Rest.move with reflexive count and sweep
equalities and the preserved frame word. For Store, heads, cache,
Frozen, RootState and Held restrict frame to their actual reads:
the menu area, root frame and higher frames, bucket heads and
occupied row slots. Exclude the callback save area beginning at
0x100010 and never claim whole-memory equality. Held needs the
restored node register as well as the cursor and bucket words.

Finally use offer_resume with x = usage h a u, y = usage h a t.
The five account projections agree by reflexivity. Supply the two
debit equations passed by paid_edge. The reserve increases by 38,
within the 56 released, leaving 18. Thus no separate offer fuel
hypothesis is needed. Remaining integration checks are the initial
cleared-head and retained-data transports and the callback memory
footprints just listed. No unconditional Lean edge claimed.
