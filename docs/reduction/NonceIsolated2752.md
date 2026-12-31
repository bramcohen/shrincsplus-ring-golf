# One common table for normalized exits

For 4.4.4.2.2.4.3–4 and 5.1.2.8.5. Use the deterministic
isolated log invocation at a fixed place p and exposed carry
of ReaderNormalizedStart2752 at 5615f31a7. Keep the same initial
state, including all count tables, counters, dummy capture
choices and zero loads, on both sides of each comparison. Use
1150000 offers as in that note. Include the higher-record
enable flag in the input. If disabled use the fixed empty cache.
Treat the isolated first-success bit used by the mask separately
if it is evaluated at a default input on disabled branches.

The proof uses only classification of the calls of a **finite
successful isolated trace**. It needs neither termination on all
tables nor a correspondence with an issuing visit. Here is an
exact transfer interface. A includes the entire finite trace,
in particular the ordered list of queries, full replies and cache
indices, extended by one value for absence through Option. I is
the set of normalized query indices and V the word type.

~~~lean
theorem common_exit {I V A : Type} (out : (I → V) → Option A)
    (used : A → I → Prop)
    (replay : ∀ h k a, out h = some a →
      (∀ i, used a i → h i = k i) → out k = some a)
    (h k : I → V)
    (supply : (h = k) ∨
      ∃ a, out h = some a ∧ ∀ i, used a i → h i = k i) :
    out h = out k := by
  rcases supply with e | ⟨a,ha,eq⟩
  · rw [e]
  · exact ha.trans (replay h k a ha eq).symm
~~~

For replay induct through the recorded number of steps to the first
exit, starting at identical machine states. At an ordinary instruction
the next state is deterministic. At a hash instruction all registers
and bytes of the input agree before the reply, so use this index of
the old trace to identify the full answer. This also gives the same
record update. By induction every earlier exit test is false and the
last one succeeds with the same trace. Uniqueness is the first-exit
argument of ReaderNormalizedControl §1. In particular there is no
need to replay a failed prefix with only a success prescription.

## Input coordinates

Use a disjoint sum of the following indices, dropping the redundant
place coordinate.

* A quarter site and nonce below five. Interpret this as the pair of
  zero loads in the reset computation. For a table h with base Z
  supply h at ringQuery (packets p Z j).
* A Ring at p on row zero or at degree less than seven. Supply h at
  its ringQuery.
* A public query satisfying PublicAt p in ReaderPhysicalEligible.
  Supply h at that query.

The zero-base tuple is injective by packets and Ring.unique, disjoint
from the second case by its row and degree and from public requests
by byte 231. Extend the lookup to all queries by a common default.
This makes the invocation a total function of the displayed coordinates
even on divergent inputs. To see that default is irrelevant on a
successful trace, maintain the cache and request invariant of
ReaderNormalizedControl §2. On a quarter miss the side index is
one of the four quarters of an owner, the nonce is below five,
and the reset bank loads are zero. Each subsequent decrement has
output degree below seven. A half miss uses row zero, first with
its ordered completed children and then at decreasing degrees.
A hit issues no fresh chain query. Root, join and offer use the
three disjoint-from-ring public tests of ReaderPhysicalPublic.
The bookkeeping and comparison cases make no other oracle call.
This is the query classification required from the isolated
operation trace. If defining the computation on the full block
first, apply the same induction on a successful full execution
to transfer to the restricted table. For the converse run the
successful restricted trace as a full execution with defaults
and use the same classification. Thus this restriction does not
change the success bit. In neither direction is a nonterminating
trace assumed to touch only the displayed coordinates.

## One installed completion

At an attached ordinary member let h be the ordinary hash and Z
its ordinary zeros. For any installed completion H satisfying
Keeps use the installed physical zeros Z'. They agree with Z by
actualZeros and the quarter field of the attachment. Write h₀,H₀
for the two normalized tables above. The public component agrees
by DirectGate.read with Fixed and bank inclusion. For an inactive
place the entire remaining function agrees. Indeed use
inactiveQuarter for every tuple entry, and readRecorded with
inRecord and RecordsLeaf for each second-case index, exactly the
two pointwise equations in inactiveVector before applying leafLabels.
This is equality of **full words**. Use the first alternative
of common_exit even if inactivity came from a duplicate success.

For active p use the actual finite success of the isolated
ordinary run, with the same cleared higher inputs. Each quarter
miss in it is an examined index, hence readExamined identifies
its tuple reply after substituting Z'. For a unary miss the
source label is in the visited list at the input degree, with
the successor packet supplied by that occurrence. For a half
pair both operands occur at the completed linked indices and
their ordered pair is in binary by construction. These give
MiddleVisit by unaryVisit and the corresponding pair case of
NonceCandidateVisits. Apply readMiddle, whose candWord conclusion
is equality of the entire word. The public cases were already
covered. Use the second alternative of common_exit. This proves
equality of the whole successful trace to the installed normalized
trace, although the two tables may disagree at unvisited ranks.

## Refill

Fix the old live member and a changed ordinary hash h' agreeing
outside its final free set. Use the completion T of the **old**
gate in ReaderPoolLaw §11. Its proof by readDeep and labels_eq
gives the same ordinary zeros after the change. Ring queries are
nongenuine, so T equals h' there. Public queries are nongenuine
by their Direct byte and shape and agree by the same argument.
Equivalently use their fixed status and DirectGate.read. Thus the
normalized input for h' is exactly the installed one just used.
The exposed higher inputs stay fixed by the successful projection
and singleton partition and the extra prescribed probes of §§8,13.
Apply the one-completion argument. For a default carry on a
disabled branch keep the inactive prescriptions on that entire
owner. Total input equality works for this carry as well.
Project the common result to cache success, examined indices,
ordered links, selected pointers and all observed labels. The
Nodup test and hence activity agree. This proves the owner
part of mask stability before requiring a new attachment.

## Away

At two usable rows with the same base and agreement on D away
from a distinct place, pass each ordinary record to its **own**
installed normalized table as above. The two installed tables
are equal. For each Ring index apply the word argument in
vectorAway, using ringRowAt, bank inclusion and inequality of
places. For a tuple index first identify the two physical zero
pairs by the deep comparison there, then apply this same word
argument. At public indices use PublicAt's away clause and bank
inclusion. Use equality of the incoming carry and enable flag
from the upper projection comparison at this place. Hence the
two installed normalized invocations are identical. Compose
the first trace equation with this equality and the reverse
of the second. This covers all four activity combinations without
first choosing a common support. In particular if exactly one
side was active, equality of the two success bits and lists
contradicts that case.

This comparison uses the isolated trace producer, its query
classification, the prescribed gates and common upper data.
The separate implication from a reached failed physical payment
to an isolated failure is still required for maskPlan.

## Filtered table and exit validation

Use this specialization for the current W21 proposal. It removes
the classification obligation for arbitrary successful executions.
Define the **mask** bit on the filtered reset computation above,
with the same fixed default at every missing address. Never apply
the unfiltered equivalence argument to an arbitrary success.
At an actual visit use ReaderPhysicalSynthetic at eac0ad2db with
this filtered comparison hash. Indeed the proof of leafLabels
uses only the second component and the quarter tuple, which the
filter preserves. The public equations use only its third component.
Hence the machine comparison works with the filter itself on
both the failure and success branches.

At a finite first success require Covered of the exit snapshot,
the presence and linkage conditions for the two children of every
present half, and the following additional test for **cache**
success. For each present index enumerate its physical vector
dependencies recursively, recording each query and answer at
each degree. At a quarter take the tuple entry then the seven
unaries. At a half take the two present quarters, their ordered
pair and the seven unaries. Require each hash instruction up to
exit to be public or to have its exact packet among these lists,
using the zero-base tuple on the synthetic side. Keep all other
control and capture checks functions of the trace and these lists.
Take the cache off on a failed test, without changing the mask bit.
Keep the Nodup test separate as before.

To use common_exit let A include the raw successful trace and
the dependency lists of its present indices, even if the test
later rejects it. Use as used indices the union of the actual
nondefault queries and these lists. To prove replay first
transfer the raw trace. The snapshot and present indices are
identical since the final memory is identical. Then induct
through each dependency list in child-before-parent order.
A tuple lookup agrees by assumption. At each later lookup the
old operand is computed from equal earlier results and hence
selects the same coordinate. This proves the enlarged output
equality including validation. Failed validation, a duplicate
or no exit all leave the entire inactive prescription available,
so no one-sided replay of a rejected witness is needed.

On an active record the lists themselves are covered by
readExamined, unaryVisit, pairVisit and readMiddle at present
ranks as above, whether or not a particular packet was executed.
Every other query of the successful trace is public by validation.
Thus the active argument works without classifying any synthetic
run which failed validation. On inactive records use table equality
as before. Both the mask bit and the stricter cache activity are
therefore preserved in the refill and away applications. For the
charging argument it remains essential to show that every actual
successful visit passes validation, so that physical inactivity
on success implies a duplicate. This is a single-visit assertion
on the paired traversal, before forgetting its final records.
