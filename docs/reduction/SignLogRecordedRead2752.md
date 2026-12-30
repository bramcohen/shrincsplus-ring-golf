# Reading Physical directly from the returned bytes

Work in VerifierRelease with a fixed d : Decoded h m and S : StepsAt P xs y.
The following test uses the profile of the decoded digest.

```lean
def ReadLiterals (d : Decoded h m) (S : StepsAt P xs y) (buf : Bytes 2752) : Prop :=
  ∃ w : Sig2752 (profileIndex d.digest),
    unpack (profileIndex d.digest) buf = some w ∧ Literals S d.fields w

theorem physical_iff_read
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
    Physical sk d S (some buf) ↔
      wire.salt buf = saltOf d ∧ ReadLiterals d S buf
```

This tests the literal implications required by the reader. It does not
eliminate them or assume that a reader service returned the machine bytes.

## From an offer to the test

Take the reached offer from Physical. Its witness yields a typed return,
the head salt equality and a tail path. TypedSig.output with the given
successful evaluation gives pack of the attached path equal to buf.
Apply pack_salt and the head salt equality and use injectivity of ZMod.val.
Unpacking this same buffer succeeds by unpack_pack. Apply the comparison
from Physical at the witnessed path.

## From the test to every reached offer

First observe that ReadLiterals d S buf and out give
OfferLiterals sk roots d S for any roots. For an offer in that predicate,
take the path provided by witness. For each j : Fin 36 the tail equation
pins the value of path j to the same memory value for every admissible
path. Hence the path is unique by function and finite extensionality.
TypedSig.output again identifies the pack at this path with buf.
The successful unpack in ReadLiterals therefore gives this very signature
by unpack_pack and injectivity of some. Substitute it in the comparison.
This argument only concerns an offer already reached. It does not need
producer data to compare the callback states.

Finally physicalOfSalt constructs the reached offer using the given
salt equality and this comparison. When a caller has chosen and
InstalledPrefix instead of the salt equality, apply physicalOfResult
with the same comparison. Thus one comparison on the returned bytes
suffices for either integration. Neither direction infers successful
evaluation from the existence of an unbounded path.
