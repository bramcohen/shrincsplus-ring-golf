# S11 on the capped image and acceptance of the issued bytes

Use SignLogIssuance2752 at 1554cf5e30 for wire, accepts and the shape of the goal. Use **SignerLog.Cap.Live** and LogCap.ScanAt from bramcohen/opus-c1-logcap at 6d6340e4e for the scan. The file called SignLogCapLive2752 on bramcohen/opus-b1-headfix instead concerns a live bucket. These are different modules. This is a paper argument, with the local machine proofs identified below. It concerns one fixed h and a successful key generation from the signing secret key at that same h. A public key chosen independently cannot be substituted.

## The replacement interface

Let F=2^25, S=15, L(j)=F−j·2^21. At ready n k use i=F−n and j=S−k. Keep n as the remaining **absolute** indices. Never set n to L(j)−i. Keep the three-way distinction among the signing image, its verifier and the original uncapped sign image.

Fix entry z, message m and the generated pk. Use a witness R n k mark st s containing the following.

* Cap.Live z h mark inv n k st s with inv=savedHistory z h, Both st.1 s, Carry z tree h mark s and j≤i. The tree is the completed common HT3 tree. Its ordered root pair Y determines pk by key generation and mark by the two stored tokens. The tape contains h(index z h x) at all x<i. It is convenient to take the total answer function, including its unexamined suffix.
* The saved top path with its payloads, links and two quotient words per side, the immutable source words, hot tables and bounds, and the field-buffer padding invariant of [Signer visit §§3–5](Uniform2754WorkerThreeSignerVisit.md). Use the actual two tokens and both quotients even if only one side was selected on earlier visits. Keep a witness of the past finite scan prefix, terminating at s before its next call. Label its prior paid failures by their actual first failing stages and their log entries, newest first. There is no hypothesis about a future success or verifier outcome.

Put ready n k s = ∃ mark st, R n k mark st s. If an implementation uses a weaker R, it must still preserve the association with the generated key and the actual saved path. Cap.Live in isolation allows arbitrary mark and table invariants. In particular a predicate solely about stable memory need not give this association.

Use the following paid continuation, where im is the installed capped signer, index is SaltWire.index and selectPhys is the log history test. The n in salt z h n is the **successor's** remaining fuel.

    VisitsCap :=
      ∀ n k mark st s, R (n+1) (k+1) mark st s →
        let i := F−(n+1)
        let a := h (index z h i)
        ∀ p, selectPhys mark st.1 a = some p →
        ∀ u, Paying s u i a p → AtPay s u i a p →
          Issued.Path h im True
            (fun v => ready n k v ∨
              Issued.Issue images2752 wire (accepts h m pk) (salt z h n) a v) u

Here AtPay records the actual route from this s to u, including the preparation, the indicated message call, and the ordinary route and history suffix. This extra conjunct avoids a quantifier over arbitrary scratch states satisfying only a projected Paying. It is supplied at the call site below. Alternatively keep all the live input fields in Paying and prove the interval insensitive to unused scratch. Use the same capped images2752 in Issue and in the initial states. The intended conclusion is Issued.Signing with F and S. Its ready argument is existential. Any consumer with the literal 26 in its type must be reindexed or use Signing.parsed first.

## One scan

With R, Cap.Live.scanAt gives ScanAt at i,j with the current history. Its live field gives j<15 and i<L(j). At n=0 or k=0 the exit premise is empty by Live.fuel and Live.slot. At n+1,k+1 run LogCap.call and use Path.steps on its preparation. Stop at the message ECALL with Path.next. The two seed limbs, current index and Loaded give

    ask m (salt z h n) = index z h i
    salt z h n = (low92(h(seed z)) + i) mod 2^92.

This is nonce_index with F≤2^64. Supply QueryAt and resume the inner path at writeHash of the actual digest a. Keep the original witnesses in ScanAt.tail (SignLogCapVisit2752), before projecting to its existential Pay or Cut. In particular keep the route frame, selected place, advanced state and history proof for this s.

1. No pick takes the increment at 0x1364. A blocked pick jumps via 0x1378 and takes restore at 0x1220. The first uses the two-step skip and the second the seven-step restore. Both test i+1 against L(j). The old x26 is retained in the respective frame. If i+1≥L(j), go to 0x136c even if n>0. Apply the ordinary two instructions and nonzero stop of Issuance.reject. This constructs a Path with reject=True for any postcondition.
2. Below that limit, use Cap.Live.more or markedNext, or convert the returned ScanAt by ScanAt.toLive. In the latter proof keep the same history from direct or marked, preserve the saved tables by the frame, and extend the observed tape by a at i. Both and Carry are unchanged on their read domains. For the toLive table field instantiate saved_iff with Carry.saved and Both.bitmap. This also works on retry with the extended history. The saved top pair and the field pads have not been written. The past prefix extends by this scan, with no new paid failure. Since F−n=i+1, the result is ready n (k+1).
3. The unblocked pick supplies Paying at 0x13c0 with the same place, row, pair addresses, bit and digest arguments. The preceding execution is AtPay. Bind VisitsCap into the second or third disjunct of Issued.Loop.step. No new message hash occurs at this bind.

These are the two fields of Issued.Loop. One cannot use uncapped Live'.ready.limit on the second paid scan. For instance after one paid failure the returned x26 on continuation is 31457280 and the former equation requires 33554432.

## Entry and the paid branch

Use [Signer visit §2 and §3.1](Uniform2754WorkerThreeSignerVisit.md) through the common top and startup, with the installed boot and walk slices. The top search is separate from the six modified heaps. Compare key generation and signing from their own loaded entries using equal secret limbs and equal h on their common top packets. The induction retains the same ordered records and child links up to relocation. Hence successful top return gives the same ordered root pair Y, and the keygen final calls give pk from that pair. A failed signing return takes the signing reject. On success copy the selected tree, install its two tokens and quotients, construct the count tables and seed, and start at 0x1238. Here i=j=0, x26=F, the paid word is zero and both failure structures are empty. The four message limbs are precisely the loaded ones. This gives Loaded and ready F 15, with the tape condition vacuous. Ordinary pieces give Path.steps, each actual call gives Path.hash, and at the scan entry use Path.next. This is the entry conjunct of Signing.

From AtPay use the selected top path, HT2, HT1, HT0 and the indicated owner height, in that order. Retain the ordinary and single-call witnesses through each local return. Use [the installed traversal](SignLogAtRequestTraversal2752.md) for all six capped sites, and the [log cap changes](Uniform2754WorkerThreeLogCap2752.md) at the exits. Within a stage a root duplicate, chain overflow or full supplier takes its actual miss, with no second pass. Carry the veto through the callback and treat a refusal according to the installed status-4 branch. On a continuation keep the same advanced cursor and diminished offer credit. Each invocation either terminates short or commits the selected pair with the trail of occupied records and the actual passing offer answer. The induction terminates by the heap measure and offer count. A screening rejection is not an issuing observation. On success keep the full record provenance at every committed slot, including the leaf nonce and child operands used to create it. This is obtained at the store by adjoining the local packet and reply to the two existing child witnesses. Link and flag updates leave these fields untouched. No successful-search assumption is needed.

For a retry retain FailureAt′ at the first failure. At payment x18,x19,x20 supply addr3 p, addr2 p and mask p. Keep the saved copies at 0x1910, 0x1918 and 0x1920 and the packed position at 4320 through the stage prefixes. Use the respective SavedFor fields of SignLogWrite2752. The HT2 exit sets the third byte at addr3 p, HT1 ORs mask p into the pair byte, and HT0 and owner append their respective branch or owner key computed from the position. These last two operations have room since the log count is at most j≤14. Use Both.frame before the handler, then the write witness inside LogCap.failure to obtain Both for the extended history. The physical exact log need not have j entries, since bitmap failures leave its length alone. Keep the actual Steps proof rather than projecting to a FixedSegment prematurely. Use the capped history convention on **this** run. The saved index is i+1, the new paid count j+1 and the history length j+1. The handler's writes leave the saved top, immutable words, hot tables, tokens and seed intact. Scratch records may be discarded. The prior partial field writes cannot change an unused high limb, by the field widths and last-writer argument in [Signer slots §§4–6](Uniform2754WorkerThreeSignerSlots.md). No pack success can return to this handler.

At 0x1450, j+1=15 takes the three-step closed slot branch. Otherwise use Cap.retry_steps with the **new** paid word and the saved index i+1≤F. Its 37 steps implement the test i+1<L(j+1). A failed test or closed slot reaches the shared reject. On continuation ResumeData.live or the resumed ScanAt plus toLive gives n,k, since 15−(j+1)=k and F−(i+1)=n. The order inequality follows from j≤i. Append the payment and retry to the past prefix and the latest failure to the history. This gives the left disjunct of VisitsCap. The running bound on prior failures is now 14. A proof allowing an earlier history of length 25 cannot be used to justify another retry after slot 15.

The remaining route reaches the selected opening. Follow ordinary writes and pack. A packing failure takes the signing reject. For a successful pack we next supply the right disjunct, including the accepting verifier path.

## From the last writers to the verifier path

Fix the particular successful pack. In this section verifier PCs are decimal. Use [Signer visit §5.2](Uniform2754WorkerThreeSignerVisit.md) for field ownership and [Signer slots §6](Uniform2754WorkerThreeSignerSlots.md) for the two exact pack integers. The signer success suffix at 0x74ac leaves the bytes fixed and reaches 0x74bc with x5=1, x10=0. This is Issued.Halt on sign. Write buf for the bytes read from [80,2832). The low 64 and next 28 bits together give F0, the paid salt t. Take b=(t,layout.payload buf). The split-salt layout reads exactly t, reinsertion recovers buf, and stamp t b=b. This establishes the output equality of Issue without identifying a typed verifier signature with a raw payload.

On verify, build the two paths from the same machine execution. Use [the message checkpoint](Uniform2754WorkerThreeVerifierPrice.md) and [the digest and unpack listings](Uniform2754WorkerThreeBytes.md). From the loaded verifier on m,pk,buf, the 14 ordinary instructions of SaltReader.initial and 17 of VerifyDigest.call reach PC 4220. This prefix reads the two salt pieces and four message words and installs the tag-3 packet. Its arguments are valid and hashInput=ask m t. End this first Path with next at the ECALL, supplying QueryAt and the following continuation. Start the latter at writeHash x a. There is no second evaluation of the message query in this continuation.

The 36 instructions of DigestGate.full reach 4368. The successful signer selection gives a passing digest test, the very same token t′, place p, ring digits, leaf indices, route bits and profile. Indeed both computations consume the same a and the payment requires the passing Digest.pick and its token comparison. The subsequent history tests do not alter a. With this profile's field radices, the split pack has remainder digits equal to the low field pieces and high strip equal to the mixed-radix integer of their high pieces. In the unpacker's division order each division removes exactly its last digit since that digit lies below the divisor. Induct on the remaining digit list. The final quotient is zero. Rejoining each low piece therefore gives the very same 180 integers, with zero unused high bits. This proves the passing parse at 6496 directly from pack success, without assuming verifier acceptance.

### Ring, then owner

Use [Ring trace §§2–3](Uniform2754WorkerThreeRingTrace.md) and [Lower inputs §§3–5](Uniform2754WorkerThreeLowerInputs.md). The forward ring recurrence doubles the previous selected site, adds the current route bit and reduces modulo 2049. The mate toggles that bit **before** reduction. These are exactly the selected and opposite sites in the signer copies. For the reverse induction write U(n,X) for execution of unary degrees n−1 down to zero at a fixed site with starting label X. If the signer captured X with n degrees remaining, the verifier starting from X returns the signer's endpoint. Induct on n. At positive n the eight packet words agree, including the degree lane n, address and full label. Both use the same h and projection. The next count is n−1. At zero use the literal unmodified.

Start at row 45 with F1 and 13+D46 remaining. The degree-34 step, if present, uses 135 and the others use 131. On every row j use the mate field F(2+j) with D_j remaining. On j<45 use the already reconstructed ordered child pair for the selected pair packet and the row cap for its unary count. Row 1 alone inserts F138, the selected quarter nonce. This gives the same initial label for the selected unary run. For j=1,0 use the actual menu fill certificates, including the opposite quarter and half marks F3,F2. A cache hit has the identical certificate. Order the two endpoints by the same route bit. Induction down to zero gives the signer's ordered halves. The verifier root call at 7376 uses kind 5, position, owner and both complete labels including their high bits. It recovers the selected owner tip.

### One ordinary sibling inversion

Put B=2^120 and N=131B. For each ordinary turn let x be the selected node, y the actual opposite node, m the modulus of their parent and Q the written field. The common label test at creation gave

    (x mod B) mod m = (y mod B) mod m.

For indexed offers both records are in the same tag bucket. For a deeper parent use the equality branch of the partner loop. For the saved HT3 tree use its matching transition. This statement concerns the parent that paired the nodes, not the node's own descriptor. It also holds for m=1. Write r for the common residue.

* For a power of two m dividing B, Q=floor(y/m) and r=x mod m, so mQ+r=y.
* Otherwise Q=131 floor((y mod B)/m)+floor(y/B). Since y<N, Q mod 131 is the high digit of y. The verifier's low candidate is m floor(Q/131)+r=y mod B. This passes the strict low check and the resulting full node is y.

In both cases the candidate passes the node bound. These are the actual unsigned operations of [Accepted bytes §4.1](Uniform2754WorkerThreeBytes.md). When m=1 still consume a field. The writer decrements before storing, hence the forward verifier cursor sees the reverse of the top-down signing order. With a₁ and a₃ the two shortening bits, [Signer slots §4](Uniform2754WorkerThreeSignerSlots.md) gives the following exact consumption beginning at F144.

    owner   256  [16]^(a₁+a₃)  512  512  128
    HT0     16  16  32  128  128  512  512  124
    HT1     1  [16]^(1−a₁)  17  32  131  256  512  512  78
    HT2     8  32  32  120  128  512  512  90
    HT3     1  [16]^(2−a₃)  32  56  128  256

Here the short-path override supplies the leading 1 on HT1 and HT3. The sum of the lengths is 36. At each owner turn invert the field, order by the current owner-index bit, and shift the index. Except at the last turn, kind 6, parent index, height, position and both full operands now give the original parent packet. Its reply projection is exactly the next selected node. The last pair passes directly to the first draw, without a merge. This supplies the actual operands at PC 8188, strengthening the control conclusion of [LoadedPath](../VerifierLoadedPath2752.md).

### Four upper iterations

At the layer l draw maintain the following invariant. The incoming ordered pair is exactly the pair whose sign callback selected the current opening. The layer, leaf and tree words are the ones selected from a. The stored field cursor points at the next ordinary record. All unused signature fields and the supplied public key remain intact. Use [Upper trace §§2–6](Uniform2754WorkerThreeUpperTrace.md) on the verifier and [Upper inputs §§3–5](Uniform2754WorkerThreeUpperInputs.md) on the signer.

1. The packet at 8280 is the little-endian integer
   4+l·2^8+leaf·2^12+tree·2^64+left·2^128+right·2^256.
   Here tree is the position shifted by 9,19,28,37 respectively. These are the callback's actual packet words. Write X for the low 144 bits of the common answer and n_l for the row count. The successful callback implies q=floor(X/n_l)<128070 C_l and q mod C_l=y mod C_l for the opposite **leaf** y of this layer. Indeed the preceding signer descent stored that remainder as target, and no intervening store changed it before the offer. C=(54398,55563,55713,55304). The quotient cutoff passes. Splitting rank X mod n_l in the same count order gives the saved digit word D. At each split the cumulative counts determine the unique interval containing the current rank and subtraction gives the same residual rank. The signer's passed screen covers every required slot of the last nine columns, so the verifier coverage mask comparison passes.
2. F(140+l)=floor(y/C_l). The computed first sibling C_l F(140+l)+(q mod C_l) is exactly y. In particular it passes the strict 131·2^e bound with e=120,119,119,120 respectively. The modulus for this sibling is supplied by the draw. It need not be a matching-node tag.
3. For each column c in order the reveal field starting at 48,69,91,112 respectively is the label at step T[c]−D[c]. The first HT3 top is shortened by one in both computations. Induct forward for D[c] steps. An empty suffix uses the literal. Otherwise the plain step packet has the same layer, leaf, column, step, tree and all label bits. For a folded step with n steps left, the template is selected by schedule(i,n−1). The earlier endpoint pairs are equal by the column induction. There are ceil(P/2)+δ templates at delay δ=0,2,3 with P plain columns. The unpaired plain endpoint is padded with zero. The two template labels and the current label, including all three high bits, are thus identical to the signer's operands. A step overwrites only the mutable template words and preserves the endpoints for reuse. Applying h and the same label projection completes the induction. In particular the last three endpoint triples are equal.
4. At 10908 the nonce F(134+l), those three high bits and the six other limbs give the selected leaf's first packet. For l=1,2 retain its low 40 header bits, change kind 1 to 9, use the first answer and two zero words and issue at 10960. This is exactly the second packet used by those two tip producers. The projection of the last answer gives the selected tip x, with the same width e as in step 2.
5. Use cut=(512,960,512,312), height=(8,9,8,8), short=[leaf≥cut_l], i=leaf−short·cut_l/2 and r=height_l−short. At level j order by bit j of i. This follows from the selected heap path, including the shortened leaves with their adjusted indices. The first merge uses the already restored y. Each later merge uses the ordinary inversion above. Its header includes the parent index floor(i/2^(j+1)) and height short+j. The tree, layer, ordered payloads and trailing zeros are the original ones. Thus each of the r merges returns the selected parent. At layers 0,1,2 invert one more ordinary sibling and order using floor(i/2^r), without a merge. The result is precisely the next callback pair. At layer 3 keep the current node and side and proceed to 12000. This proves the invariant by induction, ending with cursor 0x5480.

### The top residue and successful halt

Let x be that final selected node and y the other member of the saved HT3 ordered pair. The top match uses 524288, so their low 19 bits agree. Write floor(y/2^19)=5·75723 Q+5t′+ρ, with ρ<5 and t′<75723. F139 is Q. The digest gate matched the token of the opposite side, so the held verifier token really is this t′. The short HT3 route still chooses the correct side. For leaf<312 the final bit is floor(leaf/256), and for leaf≥312 it is floor((leaf−156)/128)=1.

By the generated-key equation, pk mod 5 equals (floor(x/2^19)+floor(y/2^19)) mod 5. This uses pkSumOf and the integer RootPack result, whose upper bound is below 2^128. Consequently the verifier computes exactly ρ by modular subtraction. Its expansion

    ((Q·75723+t′)·5+ρ)·2^19 + x mod 2^19

is y and passes the high test. Order by the side just proved. At 12276 the pair is Y in keygen order. The three packets at 12376, 12392 and 12412 are merge Y, repeatQ 0 on that reply and repeatQ 1 on the second reply, respectively. Equality follows at each step with the same h. [Upper trace §7](Uniform2754WorkerThreeUpperTrace.md) therefore gives exactly the generated key at the comparison and the successful ECALL at 12588 with x5=1 and x10=0.

For clarity, every finite execution above supplies an Issued.Path by reverse induction on its segments. At the final ECALL use next on Halt, before executing that ECALL. Prepend ordinary runs with steps and actual valid queries with hash. The first message call is the single distinguished cut and its writeHash state starts the second path. The verifier construction never uses a reject constructor, so both paths have reject=False. No subset-of-queries argument would suffice for these endpoints. Together these give accepts h m pk (stamp t b) a, closing Issue, VisitsCap and the signing loop at F,15. This argument gives no completeness guarantee for attempts returning a signing failure and makes no assumption about independence of answers.
