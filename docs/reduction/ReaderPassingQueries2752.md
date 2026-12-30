# The verifier query list at a winning replay

This supplies Machine.calls and Machine.message in ReaderVerifierRelease2752
at 4075861af. All queries below are occurrences. Retaining them in order
also gives a way to audit both packet roles and counts. Only the final
corollary takes membership.

## A list defined before invoking the machine

Fix h, m, pk and d : Verifier.Reference.Decoded h m with
candidate h d.digest d.fields pk = some pk. Put a = d.digest, w = d.fields,
k = profileIndex a, b = d.encode. Construct Q by the following recursion.
An emission of q means cons q to the recursively obtained list, using
h q as the answer in all subsequent arguments. In a sequential loop
concatenate in execution order. On a failing branch stop the list there.
This gives a total definition, including on arguments not reached here.

1. Emit Projection.msg w.salt.val m. Emit Unpack.initialQuery a w.guard.val.
   Let g = Forward.value a 46. Decode the last answer with 135 when g=22
   and 131 otherwise. Emit the ordinary list at Unpack.tag a,
   Unpack.lane a 0, count 12+g and this decoded input.
   For header H, base B and node X the ordinary list at 0 is empty. At
   n+1 emit Unary.query H (Unary.tag B n) X, recurse at n with
   Unary.decode of the answer and 131. Its value projection is exactly
   Unary.ordinary by recursion.
2. With F = RingWalk.fields a w, start at j=45 and X=Unpack.guardResult
   a w.guard.val h. Emit the ordinary list with F.header, otherBase a j,
   Forward.value a j, F.mark j. Let Z = RingWalk.ordered h a F j X.
   At j=0 return Z. At j=i+1 emit RingWalk.request a F i Z, emit the
   ordinary list with F.header, ownBase a i, rowCap i and the decoded
   reply at radix 131. Recurse at i with RingWalk.parent h a F i Z.
3. Emit OwnerRoot.request (RootWords.payload a w h). Take its projected
   answer as X and start the LoadedPath.climb recursion with tree
   (OwnerRoot.location a).val, index PathBudget.start k 0, direction
   LoadedPath.direction a and count PathBudget.repeats k 0. At n+1
   emit LoadedPath.query w i dir tree X, then increment i, shift dir
   right once and recurse at n with PathMerge.parent of the answer.
   At zero emit nothing. Ordering the final sibling gives the first P,
   LoadedPath.labels a w h.
4. For l = 0,1,2,3 emit DrawEntry.request a l P. Invert screen at
   FirstPlain.bits h a l P. If some v, append the following lists.
   For plain columns i in increasing order below the plain count take
   queryList h of the ChainDigit.ideal in FirstPlain.endpoints at i.
   For the remaining columns use List.finRange 9 in order, starting ys
   at FirstPlain.endpoints. At i use exactly addr, st, count and X of
   PairsEnd.append. At count 0 emit nothing. At n+1 emit
   Absorb.query l i ys addr st n X. Advance st, replace X by
   FoldRound.result of the answer and continue at n. Update ys by
   PairsEnd.append only on exiting this column. Append queryList h of
   (LayerBudget.packet h a w l v).run.
5. Put c = Reference.children h a w l v. Emit TreeHead.query k l c.lf
   c.tree c.leaf c.sibling. Use TreeHead.result as the starting node of
   the PathFold.eval in PathFull.climb. At n+1, on valid w i X, emit
   PathFold.query w kind tree i dir height X and recurse at n with
   i+1, dir shifted right, height+1 and PathMerge.parent of the answer.
   At zero there is no call. On l<3 take P from the successful value of
   PathFull.lower and continue. On l=3 use the final node x and direction
   dir of PathFull.top. After the passing range test append queryList h
   of Alias29.Images.Pk.root (Last.pair w.top token x pk dir). Stop.

All counters descend, except the bounded layer and column folds which
are over fixed lists. In particular the final key computation uses the
*submitted* sibling and key residue. No genuine top, prescribed packet
or earlier sign occurs in this definition. Let passing h m pk d denote
Q in this order. The target with an explicitly transported verifier is

```lean
theorem passing_list (pg : Programs size)
    (same : pg .verify (m,pk,d.encode) =
      machinePrograms images2752 .verify (m,pk,d.encode))
    (ok : candidate h d.digest d.fields pk = some pk) :
    queryList h (pg .verify (m,pk,d.encode)) = passing h m pk d
```

## An execution rule which needs no new fuel estimates

Write L s n = queryList h (Riscv.execute image n s). Use the relation

```lean
def PrefixCalls (s t : MachineState) (qs : List Query) : Prop :=
  ∃ i : Nat, ∀ fuel, L s (fuel+i) = qs ++ L t fuel
```

This forgets ordinary charges and even the length i as soon as a block
is composed. For arbitrary p and f, queryList h (f <$> p) = queryList h p
by map_eq_bind_pure_comp, queryList_bind, queryList_pure and append_nil.
Consequently Steps.execute at k proves PrefixCalls with [] and witness k.
At a valid hash ECALL use execute_hash and queryList_cons with witness 1.
The singleton is hashInput of the initial state and the successor is
writeHash on precisely its answer. For witnesses i,j in consecutive
blocks take i+j, use fuel+(i+j) = (fuel+j)+i and append_assoc. At the
final mode-one ECALL the suffix list is [] at **every** fuel, including
zero. This proves the list for every sufficiently large initial fuel.

To transfer to CYCLE_LIMIT use the following separate lemma, general in
the image. Here exit is the evaluated exit at fuel n.

```lean
theorem calls_stable (n : Nat) (s : MachineState) (extra : Nat)
    (done : (evalWithAnswerFn h (Riscv.execute image n s)).exit ≠ .unfinished) :
    L s (n+extra) = L s n
```

Induct on n generalizing s. Zero contradicts done. In the successor
case rewrite n+1+extra as n+extra+1. Fetch failure, ordinary fault,
halt and invalid ECALL have two empty lists. For an ordinary instruction
with successor t use execute_ordinary on both sides. Mapping the charge
does not change either list or the evaluated exit, so done gives the
induction hypothesis at t. At a valid hash use execute_hash on both
sides, remove the identical head and apply induction at writeHash s
(h (hashInput s)). The evaluated_hash_step equation gives done there.
These are all branches of Riscv.execute. Use images2752_verify_finished
for done at the cutoff, and take extra equal to the final existential
witness i. The prefix equation at fuel CYCLE_LIMIT now gives equality
at the cutoff. Thus this argument does not need to relate i to the
verifier instruction budget. It also avoids claiming query equality
from evaluated_execute_split, which states only a result equality.

## Constructing the relation at each cut

Take precisely the success witnesses of Reference.finished and
layers_run with an extra PrefixCalls conjunct *at construction*. The
next paragraphs specify the induction and identify its states. A
FixedSegment.closed case is never used. Where a subproof is private,
use its passing construction before hiding the intermediate states.

**Loader and first row.** Decoded.answer and Wire.unpack_eq_some_iff
give the passing digest and parse. At the state following the 14+17
ordinary instructions SaltReader.initial and VerifyDigest.call the
input at 4220 is msg w.salt.val m by the pack salt read. Apply the
singleton rule, then the ordinary rule through DigestGate.full,
unpack and the 46 forward steps. The passage to the first unary call
uses RingEntry.query. The packet there is defined from the pre-write
node. Its answer and comparison with 22 give exactly the input to
the 12+g loop by RingEntry.result. The prefix ends at the same
AtSibling as the input to RingWalk, with the lists of step 1.

**Unary and ring induction.** In Unary.Front.prepare at count n+1,
the decrement leaves tag B n. Call.request gives the complete hash
input, including the high bit in word 7. Apply the ordinary, singleton
and ordinary rules before using the induction hypothesis at n. The
radix comparison at the first guard was split out above. Every later
active base is below the special guard lane, as in VerifierGuardLanes.
For RingSibling.walk the ordinary prefix at n+1 has 14 instructions,
then the call at 7156, then 10 instructions. The tag and node equations
in the construction of Trace.more give the same Unary.query after
converting the three limbs. At zero the cursor is already at 7200,
so there is no fictitious final read. This proves the mate recursion.

Induct on j with both the selected endpoint and preserved F as parameters.
The mark is the loaded F.mark j by the field equation in VerifierRingWalk2752.
At 7200 the direction shuffle is ordinary and yields Z. If j=i+1,
the pair packet at 6888 is request a F i Z by the base and limb equations
of VerifierRingWalkModel. The nonce OR occurs exactly at i=1. Project
the reply, then apply the active unary induction at 6992. The restored
cursor and new selected endpoint are precisely the induction arguments.
At j=0 take the branch to 7260, with no pair. This gives step 2 by
associativity. At 7376 use the two ordered endpoints and OwnerRoot
header. RootWords.answer identifies the operand for LoadedPath.ready.
Thus the output is its NodeAt and Parent.Ready with the root singleton
already included.

**Owner.** In LoadedPath.loop, the merge case reads the path field and
orders the operands before the unique call. The power-of-two modulus
branch gives the recovered sibling directly. The packet is query w i
dir tree X by the merge preparation, and the readback gives exactly
the next node and shifted direction. Apply induction on the remaining
merges. In to_draw the last order and cursor advance are ordinary.
Use retain to obtain AtDraw with P at 8188. This gives step 3, using
the same witnesses as LoadedPath.from_loader.

**Upper draw and columns.** From the candidate equation invert dispatch
and Option.bind. A missing screen gives none. At a present screen use
screen_some and enter, then the following refinement of compose_run
inside Before.compose_blocks. At 8280 the request from DrawEntry.Entry
is DrawEntry.request a l P. The post-HASH loads, division, rank descent,
carry test and coverage test are ordinary. Their passing states are the
ones in FirstPlain.Done.stages. During plain column i use induction on
the remaining digit count. At zero the endpoint is the input literal.
At n+1 the setup writes the address and step, with the three data limbs
of the current node. The pre-write packet is p.query st X, and the
projected successor is ChainDigit.advance of the reply, exactly the
query_bind branch of ChainDigit.ideal. Moving to the next record and
writing the endpoint have no calls. Append in column order. The result
has FirstPlain.Done.bank at 9212.

For a folded column keep ys fixed throughout its inner loop. At n+1
the slot index is schedule i n, since the decrement precedes selection.
The pair load reads the two completed endpoints or the single endpoint
and its zero pad. FoldRound uses their high bits as well as the current
one. By AbsorbRound the packet is the stated Absorb.query, and the
reply goes to FoldRound.result. Induction gives the same node as
Absorb.ideal. Use PairsEndFields.read for the initial literal, including
j=131, then put the new endpoint. The three groups of lengths 4,2,3
concatenate to List.finRange 9 by evaluation. This yields PairsEnd.Done
and its exact endpoint vector. In the leaf block the last triple and
nonce give the first packet at 10908. At layers 1,2 preserve the low
header, update the kind and use the first answer with zero tail for
10960. At 0,3 skip it. These are precisely the query constructors of
the packet run. Reference.inputs now gives c and After on the same
machine state. This proves step 4.

**Tree and exit.** Apply Report.finish_iff to each lower value and
accepts_iff to the top. At the first merge the sibling is c.sibling,
already restored at the draw. TreeHead.Inputs gives the packet and
result of step 5. For PathFold.eval with positive count, a failed
valid produces rejected.node = none, impossible by the successful
climb. On valid, the instruction path depends on the stored modulus.
Both recover branches supply the same fields as PathFold.query, by
the path digit equations. Append its call, increase height and index,
shift direction and induct on the count with the new parent. At zero
the empty list leaves the last node intact. For layers below 3 use
the successful next_draw arm of lower_run, which is Steps, and the
Next frame for the next layer. At 3 apply Climb.top_entry. The range
test passes by accepts_iff. At 12376,12392,12412 the calls are the
merge on Last.pair and the two repeats on the preceding answers.
Unfolding Pk.root gives exactly this list. The key test and ordinary
exit end at the mode-one call at 12588. This completes the prefix
induction, hence passing_list by stability and the two output maps.

As a check, for short flags u,v the list length on this branch is

    1 + 544 + (4+u+v) + 4 + 1662 + 6 + (33−u−v) + 3 = 2257.

The ring term is (352+g)+(147−g)+45. The owner term includes its root,
and the four draws are separate from the six tip calls. No digest
computation is counted twice.

## Supplying the history

Take need q to mean q ∈ passing h m pk d. The first cons proves message,
and rewriting passing_list proves calls. Each recursive occurrence is
in need by cons or append membership. In particular a positive folded
step at a recovered endpoint gives a read even if later computations
discard its value. Use read_of_list, the verification suffix of
player_eval_win and preservation of reads by padEvents and reversal
for Machine.transfer. Instantiate pg with the capped program and same
with verify_same. Retain the log of that same replay. Every issue
in the padded reverse history is an original sign with that program's
actual answer, by induction on padEvents. Apply hiss and hans for
Machine.issues and answers. Transport novelty by d.encode equal to the
submitted bytes. This supplies the entire Machine input without
changing the surrounding sign computation.
