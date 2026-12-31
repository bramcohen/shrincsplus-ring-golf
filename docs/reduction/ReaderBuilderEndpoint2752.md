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
open RiscvZkvm.Rv64 (Word)

def finalPacket (l : Layer) (tree : Word) (f : ℕ) (a : Fin 3)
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
