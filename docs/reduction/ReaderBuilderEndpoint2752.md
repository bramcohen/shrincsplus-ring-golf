# Reading the final fold packets from any physical builder

This supplies TaggedLeaf for ReaderPaidCylinder2752 from an
agreement premise **only on actual builder calls**. It also
gives equality of stored triples across keys with those common
projections. It does not establish the placement premise itself.
Use R3uEntry2752 at astra-w17 a4561e219, the A5 files on this
branch and the opens of R3uSource2752 inside LogRows.

## 1. Exact interface

```lean
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry (A5)
open Alias29.U2752.Signer.Scan.Attached (treePC)
open Alias29.U2752.LowerLeaf (rounds plain)
open Alias29.U2752 (PairWrite Verifier)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (wireIndex plainAddr foldAddr)

def finalPacket (l : Layer) (tree : BitVec 64) (f : ℕ) (a : Fin 3)
    (ys : PairWrite.Ends) (X : BitVec 129) : Query :=
  let i : Fin 9 := ⟨6+a.val,by omega⟩
  let q := plainAddr l tree f (plain l + i.val)
  Verifier.Absorb.query (wireIndex l) i ys (foldAddr q) (rounds l-1) 0 X

def readTriple (v : MachineState) (f : ℕ) (a : Fin 3) :=
  threeWords (fun b => v.getMem (source f b)) a.val

def LastReads (l : Layer) (h : Hash) (o v : MachineState)
    (bs : List Query) : Prop :=
  ∀ f, f < LogHeap.Logical.leaves l → ∀ a : Fin 3,
    ∃ ys X, let q := finalPacket l (o.getReg .x11) f a ys X
            q ∈ bs ∧ readTriple v f a = (project (h q)).val

theorem builder_last {l : Layer} {h : Hash} {o : MachineState}
    (pc : o.pc = treePC l) (sp : o.getReg .x2 = 0x18d0)
    (link : o.getReg .x1 = resultPC l) :
    ∃ v bs, A5.Builder h l o v bs ∧ LastReads l h o v bs

theorem tagged_of_placed {l : Layer} {h : Hash} {o v : MachineState}
    {bs : List Query} {t : Tri (layerNumber l).val}
    (build : A5.Builder h l o v bs) (last : LastReads l h o v bs)
    (placed : ∀ (j : Fin (leaves (layerNumber l).val)) (a : Fin 3) ys X,
      let q := finalPacket l (o.getReg .x11) j.val a ys X
      q ∈ bs → project (h q) = t j a) :
    A5.TaggedLeaf h l o t
```

The packet definition uses the decreasing schedule argument zero,
not the increasing step index there. By cases on l its address is
layer 2,1,0 respectively, the tree word as a natural, leaf f,
digit 18,19,18 respectively plus a.val and step 52,41,52
respectively. The two operands depend on ys. No condition that
a hypothetical unasked packet has the correct answer is needed.

## 2. Recovering a packet without a membership assertion

Fix any hash g, any f in range and any a. Select this single leaf
by taking o' = o.setMem (LowerLeaf.chosen l) (BitVec.ofNat 64 f).
The address is 0x10e8 plus eight times the layer. This changes
neither seed word (16,24), x11, PC, link nor stack. The selected
value reduces to f since f < 992. Apply A5.buildOne g at o'.
Write b' for its Builder to v' and retain its leaf entry and
Leaf.Built proof. We prove

    ∃ ys X, readTriple v' f a =
      (project (g (finalPacket l (o.getReg .x11) f a ys X))).val.

Use the concrete I of SignLogA5Triples2752.builders, whose triple
function is v'.getMem at source and whose tree is the incoming
x11. The Shared proof consists of b'.tree, reflexivity and A5.flags
on the returned Leaf.Built proof. Apply b'.result shared hf from
SignLogRetainedBatch2752. Keep its ResultLeaf L and all nine word
equations W. Get ys and common from commonTable L.

Let i and q be as in finalPacket, d = plain l + i.val. Then
d < chains l. Apply Builder.marks at b', using count = leaves
by cases on l, the new selection, common, the digit bound,
foldLaw g q ys rfl and the SetupAt proof
`fun _ _ leaf col idx prev pack => foldReady pack hd small leaf col idx prev`
from KeptHead.foldRuns (small is f < 4096). This uses the
retained-mark proof only on a run with the desired selection.
At k = rounds l - 1 the returned SavedRuns gives X and
SuffixRun with length one by rounds_pos. Reduce SuffixRun twice
and unfold foldStep. Since rounds l - 1 - k = 0 we obtain

    FoldRound.result (g (finalPacket l (o.getReg .x11) f a ys X)) = ys d.

For the stored value unpack L.trace into the entry steps,
memory equality, AtChain, Via and dispatch. Apply common to this
same trace to get ActiveEnds and hence EndRead at d. In W at
3*a.val+r for r = 0,1,2 rewrite by dispatch.output.words.
The resulting LowerLeaf.source l (3*a.val+r) equals
LeafMark.endpointAddr d + 8*r (word arithmetic). This follows
by cases on l and the three values of a and r. Substitute EndRead
low, middle, high. The expression in threeWords is now

    N % 2^64 + 2^64 * (N / 2^64 % 2^64) + 2^128 * (N / 2^128)

for N = (ys d).toNat. Here PairWrite.high tests bit 128,
which is N / 2^128 since N < 2^129. The expression equals N
by quotient and remainder twice. Finally the natural value of
FoldRound.result is project by BitVec.extractLsb'_toNat and
Nat.shiftRight_eq_div_pow. The input to ofNat 129 is below
131 * 2^121 by the two remainder bounds, hence below 2^129.
This proves the assertion. By A5.agreement the same readTriple
holds at the end of **any** Leaf.Built under g with the same
seed words and x11. Use its nine equations at indices below nine.
In comparing its starting state to the one from b', transport
seed and x11 through the leaf entry by mem at 24,16 and kept
at x11.

## 3. A comparison with an actual stop

Take A5.buildOne h at the original o. It gives v, u, bs, b,
entry, built and a TracePrefix from u to v with list bs. The
length of bs is All.blocks l by b.length. Put

    u* = u.setReg .x1 (successPC l).

It has the base PC and correct stack by entry.pc and entry.kept.
It agrees with u on seedWords and x11. Apply Leaf.build_prefix h
at u*. Write v* for its result and bs* for its trace. By
LowerLeaf.installedQueries (use any Addr, e.g. .top 0) on the
two TracePrefix proofs and their block counts, bs = bs*.
The return PC of v* is successPC l by Built.pc, since masking
the low bit does nothing by cases on l. Thus it is an Endpoint
for stop l. No executed instruction of the search is included.
A5.agreement identifies the nine words at v and v*.

For any g agreeing with h on bs, apply Leaf.build_prefix g at
the **same** u*. This too ends at successPC l. Replay the h
prefix and trace under g by Issue.replay and use Issue.end_unique
against the fresh g run. This identifies the two terminal states
exactly, without assuming equal durations or treating an ordinary
return as a stop. Consequently §2 applied at g yields the displayed
existence statement there with the original readTriple v f a
on the left. The seed words and x11 of u* needed for §2 follow
from entry.mem, entry.kept and the single x1 update. No launch
with modified link or changed selection is asserted.

## 4. Forcing membership

For each f and a separately let N = readTriple v f a. Choose
z : Ans equal to one if N = 0 and zero otherwise. The projection
of zero is zero and that of one is one, so (project z).val ≠ N.
Put g q = if q ∈ bs then h q else z. By §3 obtain ys, X and
the equation for g. If the corresponding q were outside bs the
equation would contradict the choice of z. Hence q ∈ bs and
g q = h q. These same witnesses give LastReads. This argument
allows the auxiliary ys and X to depend on the altered hash.
It uses the resulting packet only after proving its membership
in the actual trace. No identification of unobserved operands
across the two runs is necessary.

For tagged_of_placed use build.cut and supply its entry and built
proofs. For storesTri introduce j,a and use last j.val with the
leaf bound obtained by cases on l. Compose the resulting natural
equality with congrArg Fin.val on placed for that packet. The
result is exactly storesTri by readTriple. At an Entry use
builder_last with req.pc, req.base, req.link. The tree address
for the normalized row then follows by Entry.physicalTree.
For two builders with a common t the two storesTri conclusions
and word_of_triple give equality of every one of the nine
stored words, even with different keys. This final comparison
uses no common raw seed, no equality of other memory, and no
universal agreement outside either trace.

## 5. The distinguished coordinate is literally q_end

In LogRows open Uniform2752.Reader.PlaceLayers and
Uniform2752.Reader.Program, using the names of
Uniform2752ReaderEndpoints. All indices below refer to valid trees.
No statement is made about padded indices outside treesL.

```lean
def termIndex (l n : ℕ) (j : Fin (leaves l)) (a : Fin 3) :=
  idxL l n j.val (18 + l%2 + a.val) (stop l)

theorem terminal_d0 (sk : SecretKey) (l n : ℕ) (hl : l < 4)
    (hn : n < treesL l) (j : Fin (leaves l)) (a : Fin 3) :
    (allSched sk).d0 (termIndex l n j a) = q_end l n j a ∧
    termIndex l n j a < total

theorem terminal_placed (sk : SecretKey) (l n : ℕ) (hl : l < 4)
    (hn : n < treesL l) (j : Fin (leaves l)) (a : Fin 3)
    (y : Hash) (q : Query)
    (seen : q ∈ queryList ((allSched sk).placeUpTo (allSched sk).n y)
      (allTrees sk))
    (tag : cls q = some (termIndex l n j a)) :
    (allSched sk).placeUpTo (allSched sk).n y q = y (q_end l n j a)
```

A direct proof can omit the general indexed equality in
ReaderIndexedPackets2752. Write c = 18 + l%2 + a.val and
k = stop l. In the four cases on l we have leaves l = htN l,
plainL l ≤ c < chainsL l, 0 < k and k+2 = widthL l c.
Every earlier chain has width at least 42, including HT3 chain
zero. Use the constant-zero hash Z. For arbitrary seed and
coefficients, in chainL with positive remaining count the last
node is zero. At one remaining turn the last node is chainNodeOf
zero, which reduces to zero, and the longer case follows by the
induction hypothesis on the nonempty tail. This does not require
startOf to be zero.

Induct through chainsLs at the desired leaf from empty ends.
Maintain all stored ends equal to zero, appending the preceding
last node at each step. At chain c take k successors in chainL.
After the first turn its running input is zero. The final query
is stepL l n j.val c k ends 0. Each getD in
VerifyChains.Fold.fromList is zero by membership or the default,
and the padding case is also zero. Hence pairL is (0,0).
Thus this packet equals q_end by TopChain.oneBlock. At index
zero of the eight words, hiMaskOf [0,0,0] = 0 and the packHdr0
expression reduces to ChainDigit.Address.low plus the masked
step times 2^33. At one both give the tree word. At indices
two through seven all words are zero. Use queryList_cons
and queryList_bind along this derivation to retain membership.
Specifically, induct on the number of skipped digits with
the starting digit and prefix generalized. For a successor
skip the full current chain and use the continuation with its
actual last node appended. At zero skips use the first factor
of the bind. Repeat for walkL at the desired leaf with arbitrary
current coefficients (refresh may return any list), then for
treeSeq at n and the corresponding bind of allTrees. Thus
q_end occurs in queryList Z (allTrees sk).

Its class is some (termIndex l n j a) by cls_step applied to
the stepL presentation above. As in UpperWalk.fixed in
Uniform2752NonceUpperMix, retain this occurrence in classified,
obtain its list index i, and apply ordered_get to good_all sk Z.
It gives i = termIndex l n j a. The length field of good_all
gives the strict bound and the getElem? equality reduces kth
at that index to q_end. By ofProgram the latter kth on Z is
exactly d0. This proves terminal_d0. Applying the same occurrence
argument to seen and tag now identifies the true packet tp at
the placed table with q. Substitute into all_placed and rewrite
with terminal_d0 to get terminal_placed.

## 6. The inverse walk and the physical source

Use UpperWalk from astra-w22-nonce Uniform2752NonceUndoWalk
and its opens. Write x for the ordinary hash, r for the raw
table, hb for bank inclusion, M = mix (rawRef r) x and
u = undo r x D. For q in queryList M (allTrees 0) with
cls q = some (termIndex l n j a), the exact identity is

    x q = u.reference hb (q_end l n j a).

Indeed sameWalk makes q a member on u.placed hb. Apply §5 at
this reference and use undoPlaced at q. This is also the
physical answer at any h satisfying Scheduled r x h of
NonceBuilder2752, by specializing that premise to q.

For the forward source y of ReaderPoolLaw2752 §10, take the
zero-secret reference z installing the raw coefficients on y.
Then z (q_end l n j a) = y (endpoint hb l n j a) by untouched,
since a PRF request has cls none by cls_prfL while q_end has
the class proved above. In the chain part take exactly the
Sched placement, swapping the true and distinguished cell
within each class. Its complement bijection is that transposition
restricted to the two complements. The rank bijection described
in §10 is another possible convention and need not coincide on
unseen words. The transposition has the same conditional
counting proof and matches the existing inverse. The ordinary
hash x after later operations agrees with placed z on all chain
cells. The later operations concern disjoint classes. For the
allTrees run, M and placed z therefore have identical answers
on its query list. At a classified query this is the chain
agreement. At a PRF query use UpperWalk.allowed and placed_off,
since z and rawRef r both return the scattered word there.
By UpperWalk.onList the lists agree. Apply terminal_placed at
z to the corresponding member and specialize Scheduled.
This yields the full physical answer y (endpoint hb l n j a).

To apply this at lower builders, the single-side induction of
NonceBuilder2752 (reference run and one physical leaf) gives
the three stored endpoint nodes from the reference chain list.
Retain the final query in each of its last three chains using
queryList_bind as there. Its class follows from cls_step,
so the preceding equation and chainNodeOf give tau at that
leaf by §2's limb arithmetic. This directly supplies storesTri.
Alternatively apply §4 when the physical trace is already
classified into scheduled queries. For HT3 use scheduledLeaves in w17 AuditTerminalPlacement2752
(0fa860315). The full TopReplay.trueLeaf also takes Attached,
Keeps, bank inclusion and a packet equality. Instead rewrite by
leavesEval at the supplied CoeffAt, reverse the equality and
apply evalList. For each reference query firstTree gives full
walk membership. At cls = none both mixed hashes return rawRef r.
At cls = some i apply the symmetric Scheduled equation there.
Use the three terminal members in layerLeaves 0 3 0. The top equality is one of lists via triples,
as in ReaderTopCylinder2752 §3. Both applications require the
member's coefficient and Scheduled facts. The inverse-walk
identity alone gives no relation for a query outside the walk.
