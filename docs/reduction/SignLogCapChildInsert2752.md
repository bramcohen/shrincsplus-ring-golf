# Owner child execution to the pending root insertion

Paper argument for the first pass. References are to W8 at 51c85db84, carbon-a1 at 19ca11836 and gemini-w15 at fa0f5389c. Fix the actual signer image, hash h, position, lower input records and owner height H throughout. The result is conditional on installed frames and the concrete list equations below. Two distinctions matter for transcription.

## Interface at the next seek

There is a gap in using the last universal implication of RootPoint.Arrival unchanged. At a genuine returning state t, replace only x27 by 0. Boundary and Fixed still hold, including the successor index, and the register change is invisible to Point's memory control and context. This breaks the radix premise of a later draw. The same issue arises for the hash ports. Neither a stronger initial state nor hiding these facts inside X solves this universal quantifier.

Use a local owner version of Arrival. Write Ready(s) for x27 = 131, (x5,x10,x11,x12) = (0,0x2000,64,0x2040), and the words at 0x2008 and 0x100008 equal to the installed position at decimal 4320. Carry the state base x2 = 0x18d0 as well. Add Ready(raised u) to the witnesses and give the final implication the extra premise Ready(t). Make the corresponding change in the continuation of Insertion.arrival. Keep the ordinary Checkpoint and use this version at both ChildSteps fields. This is a sufficient repair for the following induction.

* From insertion to the raised state use the append stores and register exceptions in Inserted, then the explicit END, return and raise updates. These leave the listed registers and words alone.
* At the sweep retain Ready along Reach, in parallel with Reach.remaining. Reload changes no memory and its scan loads leave the listed registers alone. Routed uses the root cursor and scan temporaries. For the callback use the full pair in BucketRun.resumed. Done.base gives x2, and projection of Done.snapshot onto the x27 component of SignOwnerOfferCode.regs gives the radix. SignHT0Return.Resume gives the four ports and sets the packet position to the incoming control word at 0x100008. Done.frame preserves this control word since it lies below 0x100010 and outside the other scratch regions. It also preserves 4320. The debit and pad effects are already handled in the sweep. This argument only needs the saved control word on entry to the callback.
* Apply the same preservation to the final reload and advance. For an initially empty chain use the initial Reach case and the end path directly. Thus at the actual use of the continuation in the returning case of Checkpoint.sweep one has its additional premise. No successor is needed for an early exit. The proof of ChildSteps.draws can now use that sweep. Projecting to Protected or Back before this induction loses information.

## Which lists are being executed

RootModel alone does not identify a physical signer. For example its two label_mod fields see only residues. Changing the high part of an injective encoding by a permutation preserving the low 120 bits leaves those tests unchanged and can change Insertion.reg. Require the following concrete instantiation equations independently of the good event.

Index frames by binary heap number i with root 1. At depth d from 1 through H the capacity C and modulus M used for the tag of that record in its parent are

| H | C in depth order | M in depth order |
|---|---|---|
|4|12250, 2640, 1250, 616|128, 512, 512, 256|
|5|12250, 2640, 1250, 162, 274|128, 512, 512, 16, 256|
|6|12250, 2640, 1250, 162, 77, 211|128, 512, 512, 16, 16, 256|

Interpret a record by the full little-endian two-limb payload. For the final hash of a record use low 120 bits plus 2^120 times the third 64-bit word reduced modulo 131. This fits in 128 bits. Its residue modulo M is the masked low limb since each M divides 2^64. At depth one require toLabel to encode this full value.

At a tip use the ordered menu outputs defined below. At an internal nonroot node use joinNode with equal child tags as agree, the actual ordered pair packet below, this decoder, and physical answers from h. Thus for successful child lists U,V its successful list R is the map of the packet evaluation over

    take C (disc agree U V (stopStep U V)).

Use joinNode_descendant and good_descendants recursively to obtain the successful lists and their Nodup facts. The indexed snoc and freshness used below follow by take at a valid index and nodup_getElem_not_mem_take. Here and below the lists may end before capacity. Agreement of the chosen physical model with these equations, including the tip model, is an input to this argument. It cannot be inferred from absence of twins.

## Suspension invariant

For each nonroot frame require exactly the first m entries of its successful list in consecutive slots, END at slot m. A tip has no suspended scan. For an internal node with m = 0 take STEP = CUR = 0 and both children empty recursively. For m positive take the least t for which disc through t half-steps has at least m pairs. It exists by the displayed equation. Put n = t−1 and r = m − length(disc through n). Then 1 ≤ r ≤ length(newp at n). Use STEP = n. Take CUR to be the address immediately following the r-th matching partner in the opposite array in increasing slot order. This is a physical address, possibly END, even if the partner is the last match. The two children have consumed ceil(t/2) and floor(t/2) records respectively, in the same invariant.

These are the demand indices of emitHalfStep and joinNode_lazy_demand_decomp. The halfStep_even, halfStep_odd and prefix_at_halfStep lemmas for joinNode identify the prefix within the last batch. To convert it to an address, filter the indexed opposite prefix by equal tag. Reading through slot q consumes exactly the filtered prefix through q, by induction appending one slot. Hence the r-th retained slot is unique, and starting there plus 32 bytes consumes precisely the remaining suffix. Using 32r as the byte offset would count matching slots only.

## Storage and the tip case

Frame i starts at 0x101000 + 64i. In heap order start A₂ at 0x104000 and advance by 72C per frame (two runs of 32C and two of 4C). Use P consisting of all first-run slots Aᵢ + 32j, j < C. The largest total capacity is 63620, so all ends lie below 0x800000. These aligned slots give Pool by subtraction of successive starts. Keep the installed static fields, including LIMIT = Aᵢ + 32C, LEFT, PARENT, MOD and HEADER or tip number. The two depth-one frames have their own 128 four-byte heads starting at LIMIT, within their second runs. Require zero initial heads and the initialized menu flags. These are installation obligations separate from frame spacing.

Each occupied slot carries the payload, its actual child links at offsets 16,20 and its tag at 24. Keep EntryTree at height H−d and Allocated P by induction on those links. At depth one also keep Planted in both banks. In each bucket the linked list consists exactly of the slot addresses filtered by tag in creation order. The terminal cell is the head for an empty list and last pointer +28 otherwise. Thus terminal cells on opposite sides are distinct and no old terminal cell is the new slot +28. Different four-byte cells can share a machine word. Use the disjoint half-word store equation there. Keep old trees by preserving their actual occupied fields and the menu records reachable from them. Requiring all future P slots unchanged across allocation would be too strong.

For a tip i put o = i−2^H. For request j < C ≤ 616 and side b in {0,1} read k from byte 2j+b of the pair table at 0xffb400. The table gives k < 25. Cache slot numbers in the 8192-byte area at 0x80000 + 8192o are

    half     20 + 25b + k
    quarter  5(2b+e) + nonce,   e = 0,1,   nonce = table[2k+e] < 5.

A slot spans 64 bytes. These ranges separate quarters, halves and owners. Define the pure quarter by MenuChain.spec on the two installed row records 32 bytes apart at row index 4o+2b+e, with chain header (position shifted by 8) OR 231, base 2^26+256+(4o+2b+e)·2^14, nonce argument nonce (pairTag adds 1792 and shifts the nonce by 32) and degree byte 5121. Define the half by the same chain on the two quarters in e order, base 256+o·2^15+b·2^14, nonce zero and degree byte 5120. Use the installed degree bounds ≤ 7, immutable row values and table. The pure root request has header 5·2^8 with the halves' bit 128 in bits 40 and 41, position OR (o shifted by 48), both pairs of limbs in order, then two zeros. Decode its h reply as above.

The cache invariant says every nonzero flag at +56 certifies this exact chain result, degree marks and either the nonce at +48 or the two ready quarter pointers at +48,+52. Start empty. Follow the two side iterations of the menu. On a hit the branch skips all writes into that slot. On a half miss, install each quarter pointer, testing the pointed-to flag before writing a nonce or running its chain. On each cold chain the eight successive hash steps in MenuChain.run compute the defining sequence, saving the marked value and setting the flag. Then the two ready values supply the inputs of the half chain. All writes inside the cache target the current cold slot, including half link writes while that half is still cold. Thus every already certified slot stays certified with unchanged contents, even when two different requests share it. The two selected half pointers are stored in the new tip record. The mark bound follows from a low 121-bit part plus a residue below 131 times 2^121. Together with the installed input bound and nonce inequalities this gives the half and quarter witnesses for MenuLinks and Opening.

Use OwnerMenu.run with destination Aᵢ+32j, index 32j and o < 64. The preceding cache induction supplies the values inside its exceptional memory region. In Result the twin search cannot return an earlier index since equality of both limbs would repeat the j-th successful value. Thus the twin cell and x26 stay zero, END advances 32, the stored tag is the low byte, the saved registers and ports are restored and packet word 8 again contains the position. The scratch save area [0x1928,0x1980), packet and reply [0x2000,0x2060), cache writes, destination and END update are disjoint from the other frames, occupied slots, control counters and installed source data. This proves the tip extension and preserves all older openings.

## One recursive extension

Start at the chosen frame with an outstanding request m < length R. Stop a depth-one extension at insertPC before executing the call. Return every deeper extension to the parent scan. Induct on remaining height, using the tip case above. For a join fix t' = the least half-step count producing m+1 outputs. It is at most stopStep, since the take at capacity still contains that output.

1. With a suspended cursor, reload the saved draw and begin at CUR without asking either child. Otherwise at STEP n = 2k request left slot k against the first k right records. At n = 2k+1 request right slot k against the first k+1 left records. The child has this index since n < t' ≤ stopStep. Its consumed prefix ends exactly before it. The recursive return adds just that slot. Reload the parent via PARENT and obtain the sibling by flipping bit 6 of the child frame address. The even heap index of the left sibling makes this operation exact. At this point the prefix counts are those for n+1.
2. Follow the nonroot scan (seek words 24–32 and the call at 38). The 0x3c18 dispatch takes the ordinary label path since the scanning frame differs from x6. Each iteration at words 39–42 tests the next partner and advances the physical cursor by 32. On exhaustion advance STEP, clear CUR and restart. All earlier batches before t' have no remaining match by minimality of t'. Each exhaustion reduces the number of batches left. In the final batch the indexed-filter argument forces a hit before exhaustion. This proves termination even with empty batches or a saved one-past-end cursor.
3. On a hit save the advanced address in CUR at frame offset 28. The parity branch at words 44–50 puts the two pointers in left, right order in x17,x18. The packet is the installed header
   `6·2^8 + (H−1−d)·2^28 + (i−2^d)·2^16`,
   position, left low and high, right low and high, and two zeros. Applying h and the radix reduction gives exactly R[m]. Store its limbs, the pointers, parent tag and zero link. The new suspension is the one for m+1 by construction. All child records are already occupied, so joining their two tree witnesses and adding the new P membership proves the tree and allocation assertions.
4. At depth ≥ 2 the call at insertPC to 0x3c54 sees PARENT different from x6. It returns to insertPC+4 for the ordinary twin loop. Each older record differs in at least one limb by Nodup, so at most seven instructions per earlier record suffice, no old flag changes, and advancing END completes the extension. Mode zero takes the lazy return to the parent's resume code. At depth one leave END pointing at the new record for the bank insertion.

Read these local steps against CodeAt slices of SignerLog.image. The generators describe the common bodies, while the capped image supplies the changed row setup, the scan and append calls and their dispatch code. For each ordinary edge use Prefix.ordinary and for each packet edge use Prefix.hash. The frame and item bounds above give valid aligned accesses, and the 64-byte input and 32-byte output fit at the Ready ports. The source PCs in the seek through return body (seek at 0x7798, 0x7f7c or 0x87e0), the dispatch area [0x3c18,0x3cac) and menu [0x6da8,0x7164) avoid both owner stops 0x8ce8 and 0x136c. Retain the step witnesses inside the menu proof for this conversion and for the cache write set. An existential result forgetting the intermediate states does not by itself give either fact.

## Root cut and continuation

Take X(k,s,m) to mean Ready, the installed static fields and input invariants, cache correctness, both suspension trees and planted banks at prefixes ceil(k/2), floor(k/2), zero twins, and m at least the remaining potential below. Include root address and LEFT. At zero the prefix clauses are empty. Given Point and the left or right NewEntry in ChildSteps, use Pick, RootWindow and ordinalFrames to instantiate root_fresh_descend_prefix. Its 13 steps enter the requested child without changing memory. For even k = 2j the peer is ys.take j. For odd k = 2j+1 it is xs.take (j+1). Apply the extension with index j.

At the cut x4 is the chosen frame with PARENT = x6 = 0x101040, x7 = x26 = 0. Root LEFT = 0x101080 and the root index and zero cursor have not changed. The only writes below the frame area were the menu and scratch writes described above and the hash buffer. In particular the owner control inputs, position source, pad, slots and Context survive. This gives AtChild. END = x8 = Aᵢ+32j, x13,x15 hold the two limbs and x16 is the tag also stored at +24. The tree has height H−1. This supplies every field of Insertion, with NewEntry identifying the full label. The chosen chain ends at its zero terminal cell, the pending link at x8+28 is zero, and the new slot is outside both earlier prefixes. For Append.Pending use slot alignment and range for Node and the 32-bit round trip, terminal-cell separation for apart and the zero store for zero.

Apply the Ready version of Insertion.arrival. The appended link, END update and raised state complete the pending node. The given TwoBanks transfers the two planted lists. Use Boundary.keep for child frames and the unchanged part of the root, Fixed for the input tables, menu and occupied records, and the added Ready premise for ports and position. The only altered root field is precisely the packed step and cursor word with the required successor and zero cursor. Thus X holds for k+1. The sweep group is the filtered peer prefix in slot order by the bank invariant. This works for either parity including a peer prefix of length zero.

## Local time and reserve

Count a pending depth-one record as completed at the cut for this accounting. Let F count remaining slot capacity summed over all nonroot frames and L the tip portion of F. For each internal nonroot frame with child capacity c, count c² minus the number of partner tests already made. At STEP n the completed batches contribute floor(n/2)·ceil(n/2), since each new slot tests precisely the opposite prefix. Add (CUR − peer START)/32 when suspended and zero otherwise. Each test increases the total by one, and normalizing after exhaustion leaves it unchanged. Sum these remainders as Q. For each frame at depth ≥ 2 with capacity c and occupancy j count binom(c,2) − binom(j,2) as remaining twin probes, summing to T. All four remainders are nonnegative. Use

    Φ = 12332(24500−k) + 800F + 2000L + 4Q + 7T.

In one extension let N be the number of new records including the pending one. The recursive requests form a tree with N vertices, N−1 fresh child calls and one root descent. Each internal request can start with at most one suspended suffix. Hence fewer than 2N scan segments occur, including empty segments. Apart from the four instructions per partner test, a segment uses at most 100 instructions for seek, resume, bounds, the dispatch at word 38, exhaustion or pointer ordering (the seek through advance region has under 60 words and the dispatch area under 40). Charge a fresh descent to its child and the scan following return to the parent. Each completion has at most 200 other instructions for the tip stub or match body, dispatch, twin-loop exit and return, excluding the seven per older slot and menu itself. Even allowing another 100 per request for entry and initial root descent gives less than 800N. The menu has at most six cold chains of 243 instructions each and at most two passes over the 160 words preceding the chain, since only the side loop returns backwards outside the chains. This fits 2000 per tip.

Consequently if n instructions reach insertPC and reserve is the successor Φ, then n + 12332 + reserve ≤ m. The 12332 splits into 2571 for insertion and return and 9761 for the sweep (15 + 38·256 + 18). This uses the root group bound. Callback work has its own external allowance.

| H | F initially | L | Q | T | initial Φ | room in 700000000 |
|---|---:|---:|---:|---:|---:|---:|
|4|54916|9856|23224848|23209640|621145672|78854328|
|5|56420|8768|21600368|21584408|602298328|97701672|
|6|63620|13504|21918688|21899128|621006648|78993352|

For reproduction sum 2^d C at each depth for F, take the last term for L, and for depths d ≥ 2 sum 2^(d−1) C² for Q and 2^(d−1) C(C−1) for T. The installer still owes its prefix cost within the last column, along with the initial memory facts. This calculation covers child execution and the root insertion and sweep allowance only.
