# From a successful root search to the signer return at 2,752

Fix the same hash function h throughout. Write E for the signer's initial
state on (sk,m), S for its tree entry, and p for the successful value of
`evalWithAnswerFn h (root scanFull sk)`. Write b = 0x5808 and N for
`KeygenTie.narrow p`. Let cut mean PC 0x11cc or 0x1238.

## Statement and scope

Suppose the execution from S supplies a Prefix and a TracePrefix for cut
of the same length d, with all queries common, to one of the following
states s. In both cases assume the saved return link to 0x1010, stack
x2 = 0x18d0, CallerFrame E s, Lists s and Records s.

* Direct offer. Assume `TopCall.Terminal b s (some N)`, with x17 and x18
  in lists 2 and 3 respectively in the sense of InList.
* Recovery. Assume PC = loc b 318, x4 = x6 = addr 1, Static s 1, and
  Kid representations for both children k = 2,3 with entries (H k).es
  and usable indices (H k).use for a heap H. Assume rootPick H returns
  trees (a,c) with (a.val,c.val) = p.

Then there is a state t satisfying HT3Return.Success E t p and prefixes
of both kinds from S to t with the original query list. Their common
length is at most d + 10 or d + 412807025 respectively. In particular
the BootProof.Returned bound follows for d at most 4416094473 or
4003287458 respectively. A separate argument below removes these two
numerical premises when a priced execution and a path avoiding earlier
returns are available.

This is a suffix theorem. Unfolding fullPass after leaves gives the two
cases firstPass.picked and firstPass.retry. In the latter recover runs
batchDown for 822 frames on the two flattened subtrees and maps rootPick
to the result. The simulation up to s must identify H with this heap,
or prove the equivalent rootPick equation. A physical bank invariant
alone gives no equation for p. The direct offer needs its own simulation.
When prefix queries are among the abstract root calls, calls_subset_footprint
and footprint_of_qall applied to root_common give the common premise.

## One code suffix

Let X be image.code after dropping pad b words, and J = slice b X.
CodeAt image b X holds by reflexivity of the prefix relation, alignment,
and the code length 8006. For any aligned address q at least b, dropping
pad q from J.code drops pad q - pad b from X because the leading
replicate has length pad b. Combining the drops gives exactly the
corresponding suffix of image.code. Thus every CodeAt at such q
transfers to J. Apply this to the fields of BatchImage and TopCall.Code.
No equality of whole images is needed.

Run the ordinary suffix on J. By slice_run each fetched source PC is at
least b, so misses cut and 0x1010. The same steps run on image. Quiet.sound
therefore gives both prefixes with no new queries. The last instruction
may jump below b since only its source is constrained. Compose using
Prefix.trans and TracePrefix.trans and eliminate the empty right append.

## Recovery identifies the two records

Apply RootSearch.layout to x4, Static and the two Kid proofs. By
rootPick_some_iff with the resulting alignment, choose the first matching
usable positions i,j. This gives the exact trees pickH at fuel 9 and
the First proof on prepared s. Each side has the following calculation.

Let u be the position, U the usable array and e the entry array. First
gives u < U.length. Put r = U[u]. Kid.idx gives r < e.length. Layout
identifies the selected pointer with slotAt k r after rewriting getD at
u. By kid_row the slot address fits in 24 bits, so TopBatch.small gives
its natural value (lists k).toNat + 32r. The start and finish equations
of Kid.node give listStart = (lists k).toNat and listEnd = listStart +
32 e.length by unfolding the frame address and adding zero. Hence r
witnesses InList, including all 32 bytes. On that same slot, Kid.node.slots
and node_slot give the low 128 bits of e[r].v. By pickH_val and getD at
r this is exactly the narrowed tree value.

Apply these calculations in Root.chosen s i j. Its two register updates
leave memory unchanged, so the slot and list facts transfer by memory
equality. The two node equations give TopCall.pair = N. Transport Lists
and Records likewise and apply HT3Walk.readable to the two InList proofs.
This gives Root.Readable and hence the pointer alignment for Root.accept.
Layout.children, PC, x4 = x6 and the saved link give Ready. Root.accept
on J yields the return, with memory unchanged, x17 and x18 equal to
the chosen pointers and flag 1. The cost is bounded by Root.success_le,
since each usable length is at most 7183 by Kid.size. The maximum is
(8 · 7183 + 6) · 7183 + 15 = 412807025.

## Common return facts

For a direct offer, unpack Terminal and apply TopCall.Code.accept on J.
Its cost is offerCost + 8, at most 10. The pair is N by Terminal.
For recovery take the chosen state as the source of the pair. In either
case the return has PC 0x1010 (clearing bit zero does nothing), flag 1,
the same memory and selected pointers as the pair source, and x2
unchanged from s. Thus TopCall.pair t = N. By the definitions of child
and node, chosenPair t widens these two 128-bit concatenations to 129
bits. The equation root_narrow for the original successful evaluation
makes this exactly p, even though narrowing arbitrary nodes loses a bit.

Lists, Records and InList transfer to t by the memory and pointer
equations. Applying readable there gives Chosen.bounds. Its remaining
fields follow from x2, congruence of mark, and CallerFrame.startup.
CallerFrame preserves addresses 16 and 24 below 0x2000 and every word
in [0x70010,0x710e0) inside [0x2060,0x80000). LOG = 0x58200 is also
in that interval of preserved memory and is initially zero by the
signing loader. These are all the Success fields. Pair them with the
composed prefixes and length inequality to construct Returned.

## Cost of formalization

Use one generic drop lemma with symbolic lists, one indexed slot lemma
used twice, and a common return lemma parameterized by memory and
register equations. Keep layout, rootPick, the image, and the interpreter
opaque through their public lemmas. Use monotonicity twice on the cost
polynomial and normalize only its constant endpoint. No enumeration
of entries, pairs, image words or interpreter steps is required.

## Reusing a price without charging the search twice

For a state u and natural number L let A(u,L) say that every live path
of length n from u avoiding 0x1010 at each instruction source has
n ≤ L. A live path is the empty path or a successful ordinary transition
or valid mode-zero hash transition followed by a live path. Use image
and the fixed function h in these transitions. No constraint is imposed
on the last state. A common upper bound for all such paths avoids any
need to extract a terminal state from a closed segment.

1. A is monotone in L. At PC 0x1010 it holds with L = 0. It also holds
   with zero at a fetch miss, a non-ECALL ordinary fault or a stopping
   ECALL, since in each case neither live transition is possible.
2. For an ordinary step to v with instruction I, A(v,L) implies
   A(u,instructionCycles I + L). An empty path costs nothing. A positive
   path has exactly this first transition by uniqueness of fetch and
   ordinaryStep, and ordinaryStep success excludes ECALL. Its tail has
   length at most L and instructionCycles is 1 or 4. Induction on Steps
   extends this to any ordinary segment with charge c, giving A(u,c+L).
3. For a valid hash step use the same argument with v = writeHash u
   (h (hashInput u)). Its charge is at least one since Query.blocks is
   the first component plus one. This argument requires the very same
   h on the path and in the price.
4. Induct first on Segment with false postcondition to get A(u,B+O).
   The next case is impossible, the three terminal cases use step 1,
   steps use step 2, hash specializes the universal tail to h's answer
   and uses step 3, and weakening uses monotonicity. Then induct on
   FixedSegment whose postcondition implies PC 0x1010. Closed uses the
   first induction, next uses the PC condition and the other cases are
   identical.

Consequently a FixedSegment with TopBack postcondition from S priced
at 609051 blocks and 4408522852 ordinary cycles bounds any such path
by 4409131903 steps, leaving 6962580 steps below the required limit.
It suffices for the simulation to give a live path of length d to s
avoiding earlier returns. Append the ordinary suffix above by induction
on that path. Its source restriction follows from slice_run with the
enlarged cut including 0x1010. Prefix and TracePrefix alone are not
assumed to imply the live-path property. One may generate all three
facts together by closing the empty path under ordinary and hash steps
whose sources avoid the enlarged cut.

The price proof needs two structural inductions on proof objects, one
Steps induction, and constant-size one-step inversions. Keep the length
bound universally quantified over paths so neither induction needs
dependent splitting at variable fuel. Rearrange sums over symbolic
natural numbers before substituting the two final prices.
