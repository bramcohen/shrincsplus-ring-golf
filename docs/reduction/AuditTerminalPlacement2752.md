# Terminal placement and the scheduled HT3 leaf

Review of ReaderBuilderEndpoint2752 §§5–6 at 36b31c4b1, using
the nonce sources at a4b46fa1c and the previous builder review in
[AuditBuilderEndpoint](AuditBuilderEndpoint2752.md). The placement
calculation passes. The last application of trueLeaf needs a change
to use only the advertised assumptions.

## The zero run

For a valid tree the three terminal digits start at plainL l + 6.
The last step k is widthL l c − 2 and is positive even at HT3,
where the exceptional shorter chain has digit zero. More generally
every earlier chain performs at least one step. Under the constant
zero answer, each such chain returns a nonempty list ending in zero.
This follows by induction on the positive number of remaining turns.
The start node is unrestricted. The first subsequent node is zero
and is the last node if only one turn remains.

Therefore every endpoint already appended is zero and both lookups
of the Fold table return zero, including its explicit padding case.
The input node at step k is also zero. The eight words of wireFold
with these three zero nodes are the header, tree and six zeros.
The high mask vanishes, so the header is exactly Address.low plus
(k mod 128) · 2^33. A5.TopChain.oneBlock identifies this query
with q_end. The arbitrary coefficient list obtained by refresh
does not affect the argument.

At each bind retain the desired occurrence either in the first
factor or in the actual continuation. This works up through chainL,
chainsLs, walkL, treeSeq and allTrees. cls_step gives the terminal
class. The proof of UpperWalk.fixed identifies the index of any
such occurrence in classified by ordered_get. Apply it first on
zero for d0 and the strict index bound, then on the placed walk
for tp. Thus all_placed rewrites the full answer at the actual
terminal query to the distinguished answer at q_end. The argument
does not extend to arbitrary queries with the right class.

## Forward and inverse conventions

sameWalk moves membership from the mixed walk to the placed walk
of the undo snapshot. At that member undoPlaced rewrites its answer
to the ordinary hash. This proves the stated inverse identity.
For forward comparison use the Sched.step transposition. It sends
the complement of the distinguished cell bijectively to the
complement of the true cell, even when the two coincide. The
destination is fixed after earlier replies, so conditional
reindexing preserves each sum. The two complement conventions
cannot be identified pointwise. For ordered cells 0,1,2 with
source 0 and destination 2, the transposition sends 1 to 1 while
the increasing complement bijection sends 1 to 0. Use the chosen
convention consistently in both directions. The later disjoint
operations must preserve classified cells. For unclassified
members of this walk, allowed reduces the check to PRF words,
where the zero-secret reference must have the prescribed scatter.

## HT3 with exactly the proposed inputs

In Uniform2752NonceTopTrace the theorem trueLeaf also takes
Attached, Keeps, bank inclusion and a chainPacket equality.
Use its short first part instead. In TopReplay with the opens of
that module and Scheduled as in NonceBuilder2752, the paper target is

```lean
theorem scheduledLeaves {sk : SecretKey} {r : RawTable} {x h : Hash}
    (co : CoeffAt sk r h)
    (scheduled : ∀ q, q ∈ queryList (mixed r x) (allTrees 0) →
      ∀ i, cls q = some i → h q = x q) :
    evalWithAnswerFn h (Top.leaves sk) =
      evalWithAnswerFn (mixed r x) (layerLeaves 0 3 0)
```

By leavesEval co the left side is the evaluation of layerLeaves
under mixed r h. Reverse the equality and apply evalList, so the
membership premise is on mixed r x. For any such q, firstTree
supplies membership in the full reference walk. If cls q is none,
both mixed hashes return rawRef r q. For some i they return x q
and h q, equal by symmetry of scheduled at that member. This
proves the target with no packet equality or menu data. Applying
triples and the endpoint identities gives the claimed tagged list
under the stated terminal projections. The lower application still
uses the single-builder reference induction or a classification of
the actual trace. This note is a paper argument only.
