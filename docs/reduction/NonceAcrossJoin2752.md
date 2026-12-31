# The common join on the two return routes

Transcribe the joins of ReaderPhysicalPublic2752 at 62e02bb5d and
the deep match of ReaderPhysicalTraversal2752 for AcrossMatch.

~~~lean
def JoinAnswers (q g : Hash) (p : Place) :=
  ∀ {s : MachineState}, (TopHash.header s).toNat % 4096 = 1536 →
    (s.getMem 0x2008).toNat = Packets.pos p → g (request s) = q (request s)
~~~

Public agreement implies this by publicJoin. For j at least four,
use the tag after rewriting TopHash.header by l.hit.ptr. For j
two or three rewrite once more by the descriptor and apply
JoinHeaders.residue. The tree equation comes from the left
descriptor. In both cases the two requests are equal by the
original operands proof, since rows, heap, headers and trees
are still paired. Apply MatchedRow.run or childEntry with g on
the right. Rewrite the right record and, for the deep case, its
twin witness by request equality and the displayed answer
equality. This leaves the two execution traces with their own
hashes. Use the original singleton permission proofs and the two
stable word proofs for OwnerWalkFor q g.

At a child the pending fields now agree on the left answer.
Move D through the two copies by MenuMoves. This is StagedFor D
with the original charge 42. At a deep frame Sound.stored, veto
and the descriptor transfers give the original two Returned
records, common twin, left WriteAt and bumped sound book. The
bound is 7*c j+55. Use the same copies for D and the original
directory, control and head updates. Pop the waiting frame,
return to its parent and apply BothFor.fresh. The left saved
cursor and chargeDeep give the bound for this fresh row plus
the walk at most rank minus forty, which is strictly below B
by the AcrossMatch premise. Recurse and prepend.
