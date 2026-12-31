# One bit decides success of the band evaluator

Use Uniform2752InteriorBandTargets with Uniform2752InteriorBandValue open.
This addresses 6.2.2.8.1 for arbitrary inputs, including empty blocks,
repeated changes, multiple first dates and zero coefficients.

```lean
def cleanStep (clean : Bool) (B : BlockIn) :=
  B.first || B.flags.all (fun fi => clean && fi.locals.isEmpty)

def cleanSource (clean : Bool) (B : Uniform2752InteriorBandMatrix.BlockSrc) :=
  B.first || B.flags.all (fun fi => clean && fi.locals.isEmpty)

theorem success (den front : Nat) (T0 T4 : Vec) (blocks : List BlockIn)
    (initial : List Nat) :
    (value den front T0 T4 blocks initial).isSome = blocks.foldl cleanStep true

theorem sourceRecur (K : Uniform2752InteriorBandMatrix.Consts) (den front : Nat)
    (T0 T4 : Vec) (blocks : List Uniform2752InteriorBandMatrix.BlockSrc)
    (initial : List Nat) :
    RecurTarget den front T0 T4
      (blocks.map (Uniform2752InteriorBandMatrix.toBlock K)) initial ↔
        blocks.foldl cleanSource true = true
```

Adding any change leaves a nonempty list. For an empty list it appends
a singleton. For a nonempty list it either maps or appends. Thus after
folding the changes emitted by one flag, the accumulator is empty iff
it was empty and the emissions were empty. For a first-date flag the
emissions are always empty. Otherwise they are a map of a concatenation
of two maps, empty exactly when both the previous block's changes and
the flag's locals are empty. All flags in a block see the same previous
block. By induction on the flags, emptiness after their fold is the
conjunction of initial accumulator emptiness with the test above.
An empty block therefore resets even a dirty state. For example, a
non-first block with one local followed by an empty non-first block
succeeds. Requiring an explicit first date after every local would be
too strong.

Induct over blocks with arbitrary incoming state. At the start the change
list is empty. At termination its emptiness is precisely the option test.
The translation toBlock preserves the first bit and maps the two lists
whose shapes matter, so the same fold works before matrix evaluation.
Apply recurTarget_iff from JointRecur2752. The test reads no matrix
entries, weight, denominator, terminal vector or initial value.

In particular a prefix followed by a first block and a suffix with
empty locals always succeeds. This sufficient version applies without
computing the prefix or even enumerating its flags.
