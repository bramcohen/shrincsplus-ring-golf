# Comparing the two walks at a chosen side

This is the movable relation for ReaderPhysicalCold2752 and the
independent banks of ReaderPhysicalSynthetic2752. Keep the indices
of the actual probe fixed, including its owner, side and key.

~~~lean
structure SideReads (q g : Hash) (p : Place) (o : Fin h.count)
    (i : Fin 2) (k : Fin 25) (L : Finset (Slot h)) (s t : MachineState) : Prop
~~~

The fields are High s t, Degrees t and the following two rules.

* At any two starts reached by KeptCopy from s,t, take a common
  Chain.Header for p, j : Fin 2 and n : Fin 5 with nonce at the
  left start, k and j equal to n. For two Arm proofs at this
  owner, side, key, child and nonce, the root of the right spec
  under g equals that of the left spec under q. Each degree is
  read at its own start.
* For Growth q p L M from s to u, Paired M u v, the same header
  condition, both nonce equations on u, both quarter memberships
  in M, both Linked proofs and the memory and register equations
  of HalfPath.call, compare the spec roots in the same order
  using the two current degrees. No difference of nonce values
  is required.

Given two copies and left Growth, transport the first fields by
the two input frames as in MenuData.move. Precompose the first
rule by copies and the second by Growth.trans. At a current
call use the identity copies or identity Growth. For the old
one-hash instance, move MenuData to the two starts and through
the Arm holds and use loads followed by Chain.sameRoot. For
halves move Paired through the two unchanged memories and apply
live.root at the two children before Chain.sameRoot.

For mixed sides require the actual bounded probe key, a valid
owner, OrdinaryRows x a, History x.h x.p a L s, LocalSeek x.p y b,
MixedData at this height, the height equality and vector equality.
The label bank in the history can be chosen independently of the
initial physical bank. Apply copyLabels to history.copy to replace
just the left SameLabels. Use the original right labels, high
comparison and degree bound. At a later arm the left high table
is still the initial one by the copy. Thus SquareTable.Correct
from mixedSide at the probe supplies the coordinate after
commonNonce. Split j into zero or one to identify its Boolean
and apply mixedArm. At a later half use Growth.advance on the
given history and the copied high table for both nonce equations.
Apply mixedHalfCall to the actual membership and launch evidence.
Neither rule identifies the physical starting states.

At each link pass the nonce equation through the turn by
Hold.mem.nonce_eq. At a test, begin or probe use Growth.stay on
the cache frame. After the first quarter use its actual Growth
before the second, and after both use their composite before the
half call. The flag, charge and birth proofs are unchanged, as
are all left paths. Each right path uses g.
