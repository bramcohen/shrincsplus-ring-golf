# Carry the exact lower heap through retries

A Produced derivation alone permits different hash functions on
successive steps. Keep it for the existing record bounds and add the
archive for the one fixed function f used by together. The stronger
success tag is

    def ValidTag (l : Layer) (I : Inputs) (h : Hash) : Option Heap → Prop
      | none => True
      | some G => Produced l I G ∧ Archive l I h G

The initial heap has no records. In each recursive call, apply
Archive.search to the very same stopping index and early proof from
commonSeek. When a callback retries, resumeAt gives AtSeek with that
same heap, so pass its archive intact to the smaller call. On a win
the tag is exactly some of this heap, and on failure it is none.
The peer model needs no new premise since the archive is about the
shared logical heap.

Retain a witness in the success case of AlignedAt indexed by the
physical input s and output t. It contains the Builder from s and
Shared triple table at its result, the tree number, the archive,
Links, and a RootHit with a View into t. They share I and the same G
from ValidTag and Won. This is available for each f separately from
commonBuild and matchModels. Specializing to x.h in LowerReturns.product
therefore carries the archive and original triple build into StageReturn
for the identical states of each retained lower path. This reasoning
requires no transport between hashes.
