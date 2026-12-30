# Synchronizing the cache view with a reached successful callback

In ReaderPhysicalHit2752 the statement of Realized retained an
existential Live.Hit and a separately quantified OwnerView. Even
though snapshotOfOffer used a common witness, a later proof could
not use this equality. Retain the witness before existential
elimination. Use the same parameter positions and the same view
for both the cache and the successful offer.

First strengthen the returned offer lemma to give

```lean
theorem ReturnedOffer.reachedHit {x : Paid} {v t : MachineState}
    (out : ReturnedOffer x v t) :
    ∃ a b i, Live.Hit x a b i ∧ Reached x a i t
```

Here Reached contains the prefix from the first seek a to i, arrival
from x.t at i, a typed return there and a common terminal state with
packing prefixes from i and t. In the paired budget induction, keep
the successful prefix and compose with Front.pre and Front.left.
Prepend the arrival at ring entry given by the cut. Pack the typed
return and compare this completed path to the path through t. Both
begin at the same ring entry and end at endpoints. sameOwnerEnd
identifies the two packed states even for different prefix lengths.
The retry case gives the previous contradiction with issuance.

Destructure Hit once. Keep its height, two arrays, slot set, state
s, peer state, held inputs, occupied roots, menu reads, callback
Done and register x10 equal to one. In Realized require these at
the exact height, slot set, arrays and s of the supplied OwnerView,
together with Reached for the same i and a ReturnedOffer ending at t.

The callback exit must be select. Stop, last and veto contradict
x10 = 1 by their Back equations. Resume contradicts it because
x10 is 0x2000. Hence the status is one, the veto is false and
Children s (regs s) i holds. In particular we recover all four
register loads at the reached return from the two roots of this
same cache view. This argument does not assert that the state s is
uniquely determined by the typed result or that the paired search
is independent of the upper inputs. Those require separate replay.
