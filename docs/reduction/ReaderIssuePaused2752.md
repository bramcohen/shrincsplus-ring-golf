# R3 on SignerLog, a paused prefix and two first-pass conclusions

This supplies the induction and interface details for
[ReaderIssueBuckets §§2–4](ReaderIssueBuckets2752.md). Use the
strengthened short and old-width pairs of ReaderShortListsLog2752
including the stopped comparison in the R2 revision c58c5966a3.
Use the installed image throughout. The lower Heap names refer to
the traversal snapshot 2a90ec48e. They indicate where to prove
the transition equations, without assuming that the owner is an
instance of the lower machine.

## 1. Exactly one overflow test

The two references at indices 2 and 3 are internal joins for every
row. For each, use all n prospective output slots in R2, even on
samples where few such slots are demanded. At the first failed
test, if it is overflow, the 257 occurrences are committed reference
values. Earlier reuse or shortage has already been excluded on this
branch. Each of those values has the low 120 bits of its designated
reply. This is an inclusion in the prospective overflow event.
Take the probability on the full product, without conditioning it on
the earlier tests. The two counts are by side. Do not pool them.

With the strengthened R2 loss field there is nothing to charge in
R3. For a separate transcription of ReaderIssueBuckets §2 the
following completes the alternative calculation. For each prospective
low word W put B = d·floor(2^120/d). Keep W mod d if W < B and
otherwise redraw an independent uniform tag. Each residue occurs
B/d times in the first interval. Hence each output tag has mass
(B/d)/2^120 + (1−B/2^120)/d = 1/d. Independent auxiliary coordinates
preserve independence. The probability of any redraw is at most
2n·(2^120−B)/2^120 < 2^−98. For a side and tag let p_t be its mass
at t occurrences in the redrawn product. For 257 ≤ t < n,

    p_(t+1) · (t+1)(d−1) = p_t · (n−t).

Thus p_(257+j) ≤ p_257 ρ^j for ρ=(n−257)/(258(d−1)) < 1.
Multiply the finite sum by 1−ρ to telescope. Taking the union over
2d choices gives the exact integer comparison of §2. Recomputed
values with A = 258(d−1) are below. The final comparison uses full
integers even for equal bit lengths.

| row | 2nd | A−(n−257) | v | bits left, right | left < right |
|---|---:|---:|---:|---|---|
| owner | 2474752 | 23356 | 191 | 67683, 67684 | yes |
| HT0 | 2631528 | 21380 | 159 | 73806, 73806 | yes |
| HT1 | 1446120 | 10853 | 85 | 58279, 58280 | yes |
| HT2 | 1977840 | 12231 | 79 | 71346, 71347 | yes |

For HT, add the tail and redraw to any_short_le and the incomplete
block remainder before weakening. At denominator 2^(e+10), e≤52,
the added numerator including remainder is bounded by
2^−17 + 2^−36 + 2^−25 < 1 < 1279. Keep repeats separate as in
Cover.loss_le. For owner at denominator 2^46, the repeat, redraw
and tail add at most 2^−45 + 2^−52 + 2^−145 < 1 < 39.
These are alternative proofs of the same loss field.

## 2. The state of a join paused on an output

Fix an arbitrary replacement v and split it once into nondraw q
and judge function g. Assume h : ¬ short q. Use references computed
only from q and the fixed row inputs. At an internal node with old
child length m let X,Y be its left and right lists, let R test equal
parent labels and put

    S_s = Match.newp R X Y s
    D_s = Match.disc R X Y s
    D_0 = [],   D_(s+1) = D_s ++ S_s.

Keep occurrence indices as well as values. Projecting the indices
through X,Y gives these equations by the definition of newp.
Let u be the old output cap here, or the old offer count at root.
Nonshort gives u ≤ length D_(2m). At a nonroot join the reference
is the first u pairs mapped through the site's ordered join and
reduction. At root keep the pairs themselves.

At a boundary after r outputs use one of these two states, also
allowing the row-entry state below during a demand.

* **Idle(s)** has 0 ≤ s ≤ 2m, STEP=s, CUR=0, r=length D_s.
  With j=s div 2, b=s mod 2 the child lengths are (j+b,j).
* **Scanning(s,c)** has s<2m. The supplier at index j has returned.
  Child lengths are (j+1,j+b). The partner prefix of length J=j+b
  is frozen. Let F(c) filter partner indices in [0,c) by the
  supplier tag and orient them as (j,i) for b=0 and (i,j) for b=1.
  Then 0≤c≤J, STEP=s and r=length D_s + length F(c).
  The already consumed pairs are D_s ++ F(c). The remaining part
  of this strip is the same filter on [c,J). At fresh row entry
  c=0 and CUR=0, with control in the row after child return.
  A suspended scan has c>0, c−1 was a match, and CUR is the
  nonzero saved cursor specified below.

Distinguish fresh row entry from idle by the control phase. Running
seek again at fresh row entry would demand a second child. At a
suspension c=J is legal. It means that resuming this row finds
nothing. The physical frame has not advanced STEP yet.

For every nonroot frame require END = installed START + 32r,
and each committed record at that offset has the reference payload,
tag and child pointers to the installed slots. Mutable bucket links
are specified separately. Keep these facts recursively for both
children and retain the waiting ancestor frames, count banks,
header inputs, saved caller and outer controls. During descent mark
the parent as waiting for the indicated single child return. Its
STEP and pending supplier index stay unchanged. At root r counts
offers, with no root record write.

### Two different cursors

Below root the saved CUR is the low 32 bits of
recAddr l other c. The address bound applies through the one-past
slot. Hence curIdx_eq gives c even at J. At fresh entry start the
row at zero directly. firstHit on J−c returns none exactly when
the filtered suffix is empty. Otherwise its least offset i gives
partner c+i. rowNext saves c+i+1 before matched, and hitLeft and
hitRight give the stated orientation.

For either root child maintain, for each tag a, the list of
installed slot addresses of precisely the committed indices with
tag a, in increasing order. Its head cell contains the first
address or zero. Each member's link at +28 contains the following
address or zero. Initialize all heads at the installed LIMIT, with
128 cells per child. At insertion the old subsequence has length
at most 255 since the new member also occurs in the tested final
list. Nodup excludes equality of both stored words with any earlier
member. This gives both clauses of Fresh for the root-child join.
Traverse to the null cell and splice there, also writing a null
link for the new record. This preserves every other chain, including
the opposite side. The 256th member can be inserted. A lookup may
read all 256 members.

At the root the fresh chain is tagged_eq applied to the frozen
partner prefix. It is the map of F(J) to partner addresses. After
a hit on partner i save **the address** recAddr(other,i)+28 in
CUR, truncated to 32 bits, and set the ghost c to i+1. The cell's
contents may be zero. To prove the resume equation split the
chain as A ++ [y] ++ B where y is that slot. The link-cell
addresses fit in 32 bits and are injective by the 32-byte stride.
No member of A has the same link-cell address as y. Induction
on A in linkAfter therefore returns B exactly, including B=[].
Thus rootRest is the partner-address projection of the filtered
suffix. rootNext takes its first element or executes advanced.
Neither cursor is an offset into a reference-width allocation.

## 3. One demand, with an explicit decreasing argument

Prove by induction on subtree height that whenever r<u, one demand
from the above boundary emits reference output r in finitely many
steps and reinstates the boundary for r+1. Generalize over the
whole disjoint environment, all other suspended frames and valid
cache states. At entry r<u≤installed capacity makes END<LIMIT.
After a final commit END=LIMIT is allowed. The next demand lemma
cannot be applied in that case. For the root use the same statement
up to arrival at the next offer, without executing the callback.

For tips, the offset divided by 32 is r. Use ReaderFirstPass §4
for the HT triple at this site, the first packet with that nonce
and, at double tips, the complete first reply in the second packet.
Use the same 119 or 120 low bits and high residue as in the
reference. A join above the tip uses the reduced two words in
left-right order. Its own new label uses the low 120 bits.

For an owner tip use the following cache invariant, quantified over
every owner z. In its 8192-byte region each 64-byte slot with live
flag 131 at +56 has the reference endpoint at +0, the captured
triple at +24 for the prescribed degree and the link data at +48.
Unused slots have zero live flag and otherwise unspecified contents.
Quarter keys are 5(2α+β)+v₀ for side α, child β, nonce v₀<5.
Half keys are 20+25α+h₀ with h₀<25. They are injective in their
respective ranges [0,20), [20,70). A live half also has both live
quarters at the addresses in its links.

For i=w²+j with 0≤j≤2w define P(i)=(w,j) if j<w, otherwise
(j−w,w). The ROM pair at 0xffb400+2i is P(i) by LowerInputs §3.
For the three profiles, i below 616,274,211 bounds the coordinates
by 24,16,14 respectively. Apply P again to each half index to
obtain quarter nonces below five. Prove ensure-quarter first. On
a hit read the stored value. On a miss use the two normalized
row-two zeros and nonce, then degrees 6 through 0. Induct down
the degrees with equality of the current triple. Capture only
copies the prescribed intermediate triple. Store endpoint and
nonce before setting live. For ensure-half use ensure-quarter
twice, using the disjoint keys to retain the first result, then
the same eight-call induction with the two ordered endpoints.
Install both quarter links before setting live. For the tip use
ensure-half twice, record the half addresses at +16 and +20 of
the output slot, and use the ordered half endpoints for the root
packet. Restore saves and the position word before leaving the
menu. This proves the invariant by induction on actual requests.
It permits pauses and does not require all prospective slots to
have become live.

For a join use a second induction on 2m−s, with a local row lemma
for the already supplied case. The row lemma performs no child
demand. Apply the cursor equations to its filtered suffix.

1. In Idle, s=2m contradicts r<u≤length D_(2m). Hence j<m.
   Apply the smaller-height theorem to the supplier with count j.
   The sibling's count remains J. Enter Scanning(s,0).
2. In Scanning, if the suffix is empty then F(c)=S_s, so
   r=length D_(s+1). The child lengths (j+1,j+b) are the idle
   lengths at s+1 for either parity. Clear CUR, increment STEP
   and use the smaller second induction argument at unchanged r.
3. Otherwise let i be the first matching partner left. Then
   F(i+1) is F(c) followed by precisely this oriented pair.
   Because D_(2m) extends D_s ++ S_s, this pair is at index r
   of D_(2m). Save the cursor and retain Scanning(s,i+1).
   At root yield the offer. Below root form the ordered packet,
   obtain its reply from q and commit reference record r. At a
   root child use Fresh from §2. Deeper down, Nodup excludes a
   twin at every earlier slot, so the flag and x26 remain clear.
   Keep the same disjointness on tip commits. Return to the waiting
   parent with count r+1, without advancing STEP again.

In Lean, for each positive second induction argument define the
row lemma first using only the earlier induction hypothesis on
exhaustion. Use it both at fresh entry after descent and at the
given suspended boundary. This removes any recursion at unchanged
height and unchanged 2m−s. Initial installation gives all empty
prefixes. Frame separation restores the other boundary facts on
each return. The root proof stops at the requested match even
when a larger installed square would contain more.

## 4. One callback and the false-exhausted suffix

Let U=(data ℓ).offers and define T(i)=BitVec.ofFin (g (pairs q h i))
for i : Fin U. For t+n=U use the suffix tape

    T_t : Fin n → BitVec 256
    T_t(i) = T(⟨t+i.val, by arithmetic⟩).

The successor tape i ↦ T_t(i.succ) equals T_(t+1) by Fin.ext and
addition. At the t-th root match the two values occupy the ordered
argument registers. The four payload limbs encode left + 2^128·right.
Use the fixed judge digit and parent from the address and the
DrawSplit coordinate equation to identify the actual answer with
T_t(0). This uses the judge component of v, never that of the old
argument x.

Use Policy.step_accept at unitPolicy ℓ carry. Its request is carry,
wide is false, rule is strict and the state update returns unit,
regardless of both post-decrement counters. By
[DrawJudge](../../src/Uniform2752DrawJudge.lean) use
accept_strict_eq_ok and bad_iff_offered_sdiff_selected. Unfold
offered and selected as filters and eliminate the univ membership.
The selected test implies offered by mem_selected_iff and
mem_offered_iff. Thus the callback cases are exhaustive.

| judgeAll on this reply | policy step | callback x10 | PAD |
|---|---|---|---|
| ok | issue | 1 | unchanged |
| bad | retry () | 4 if PAD+1=14, else 0 | add 1 |
| neither | skip () | 0 | unchanged |

For the installed callback use the quotient and unranking checks
of ReaderIssueBuckets §4 and UpperInputs §§4–5 with the actual
count banks. At a column with residual z below the count C, the
prefix sums of the ordered suffix counts start at 0 and end at C.
Take the first upper endpoint strictly greater than z. Zero-size
buckets are skipped. Subtract the preceding sum, obtaining a
residual strictly below the chosen count. Iterate to identify the
digits and hence the screen. The Boolean equivalences above convert
that machine decision to the policy. They do not by themselves
prove the instruction trace.

Induct on n with the following premises at a root seek boundary.

* t+n=U and the consumed prefix has length t, with §2 in force.
* The physical counter equals installed offers minus t and is
  at least n. PAD+k=14, target is carry, x7=x26=0, the caller
  link and controls are saved and the ports ready.
* exhausted (unitPolicy ℓ carry).step n k () T_t = false.

By HonestRetryTape.exhausted neither n nor k is zero. Write them
as n′+1,k′+1. Use §3 once and save the advanced cursor. Decrement
the physical offer counter once. Preserve x4,x6,x7,x17,x18 and
x26 through x31 in control+24 through control+104. The reply and
digit writes spare those saves, the heap and the cache. After
restoration the installed caller tests four, then nonzero, then
remaining offers.

* On issue return one through the saved caller link. In particular
  n′=0 and even a zero physical remainder are harmless here.
* On skip unfold exhausted to get false on n′,k′+1 and the
  successor tape. Thus n′>0. PAD is unchanged.
* On retry obtain false on n′,k′, so n′>0 and k′>0. The new
  PAD is 14−k′<14. The callback returns zero and the local
  status-four branch of SignLogRefusal cannot fire.

In either continuing case the physical remainder is at least
n′>0. Restore the ports. The next seek uses the same suspended
root with t+1 consumed, including a saved tail-link cell containing
zero. Apply the induction hypothesis. Start with t=0,n=U,k=14.
This gives a finite first return. For every concatenated segment
retain exclusion of the saved caller PC at each source, allowing
the last edge to land there. Use the local tree, helper, menu and
callback windows for this exclusion. No global fuel assumption
or continuation after success is involved.

## 5. Exact projections and transcription order

1. Supply R2's split, short, embedding and loss once. For a disabled
   upper tag use the given address, the constant zero triple array
   in Tri of ReaderRowsLog §3 and carry zero for these fields,
   using the same uniform R2 estimate. For an enabled
   tag use its actual address, tri and carry. For owner use the
   carry in Uo.t p x, including its prescribed default.
2. Prove the pure strip extension, ordinary firstHit and linkAfter
   suffix lemmas, then the chain insertion lemma. Instantiate the
   installed transitions for HT and owner separately. Prove the
   two cache operations and tip commit before one-demand induction.
3. Prove the judge-to-step table, tape-tail equation and installed
   callback restoration. Combine with one demand by the n induction.
   Carry the first-return property through the same proof.
4. For UpperFacts.issue introduce v,h and false exhausted. Assume
   (U.e a x,v) ∈ U.zeros a. The disabled case is impossible by
   construction. Open a completed zero witness in the enabled case.
   Its address, tri and incoming carry are those of U.e a x, and
   its restriction to this block is v. Use R1's live input and
   query identification on that invocation from frame setup.
   Apply §4 on the very same invocation. Its first caller return
   has x10=1, contradicting the zero witness. To compare lengths,
   stop both paths at the caller and evaluate at their maximum
   length. Neither can pass through an earlier caller. No execution
   of x with the replacement inserted is required.
5. For OwnerFacts.issue rewrite Uo.nb p ((L.leaf.place p).install x v)
   to ⟨p,v⟩ by fresh and function extensionality. The position in
   Uo.t p x is p by definition. Its carry is fixed before choosing
   v and the higher set misses this block. Start the isolated
   zero-base computation of ReaderRowsLog §4 with that carry,
   PAD=0, cleared cache and the stipulated count tables. Apply
   §4 with its own oracle extension of v. Every required query
   uses this block, so the default outside it is immaterial.
   Supply the finite first return at 0x7190, 0x7248 or 0x7300
   according to width. This is exitOne directly, even in the
   default-carry case. Do not infer it by excluding a physical
   completed zero.

The remaining machine work is verifying the named transition and
frame premises on the installed code. In particular the old-image
test runs of ReaderFirstPass §6 do not discharge them.
