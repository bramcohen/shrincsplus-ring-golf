# Identify the slot of every cold arm

Specialize AuditReaderNormalized2752, steps 1–2, and the packet
lemma of NonceMixedPackets2752. At each arm retain, alongside
the root equality, the following predicate for the actual slot
z and list xs of Chain.requests.

~~~lean
def InsertCalls {p : P} {h : Height} (g : Hash) (z : Slot h)
    (xs : List Query) : Prop :=
  ∀ q ∈ xs, ∃ (o : Owner p) t i k, Birth o t i z ∧
    q = ringQuery (Ordered.dependency (vectorAt p (Ordered.canonical p) g) o t i k)
~~~

For the quarter use the owner reindexed by value at the route
height, sector t of the parent and child side j. Take the rank
branchIndex ht i j. Its Birth equality is the reverse childSlot
at the snapshot with this height and size, using the actual nonce
equation. Apply syntheticQuarter. Rewrite childFill_eq to get
the literal quarterFill with that nonce. Both right loads are
the ones for this fill by Arm.left, Arm.right and MixedData.loads
after the two holds. Thus apply the membership part of listedAt
before choosing any suffix K.

For the half retain the right AtRank built in mixedHalf. Take
the actual slot halfSlot o j k. The rank passed to mixedHalfCall
at mixedReads has value k.val by construction, with its bound
from mixedSide. Use this equality in the half clause of Birth.
The two register equations and copyLoad across the unchanged
arm memory identify the inputs by linkedReads and quarterAddr.
Use the same membership argument. This uses no assumption
that a half rank can be recovered from an arbitrary pointer.
