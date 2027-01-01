# The eight words at an arbitrary builder turn

W21.149 transcribes the packet part of NonceBuilder2752 at 71d1dccc5.
For f,d and the reference endpoints es set q = plainAddr l tree f d.
Take the invariant below before and after a turn.

~~~lean
def PacketAt (l : Layer) (tree : Word) (f d : ℕ) (es : List Node)
    (s : MachineState) : Prop :=
  FoldAt (plainAddr l tree f d) d (TopChain.table es) s ∧
    (d < LowerLeaf.plain l → PlainAt (plainAddr l tree f d) s)
~~~

Use foldReady and plainReady on the same PacketExit. By turn_spec,
the header and index are preserved. Earlier.keep transfers the
endpoint reads. In the plain case compose the pad equations from
turn_spec, Fed.plainCase and the old PlainAt. For the physical
query use the proofs of PlainAt.query and foldQuery with an arbitrary
flag. The only AtMark projection used by either is step.

Use oneBlock as in TopChain.single and triple with symbolic layer
and tree. Word one is now the tree. Word zero uses the same one
or three high bits. For the plain case rewrite stepL directly.
For the fold case write d = plain l + i.val for i : Fin 9. Its
schedule time is rounds l − 1 − k because widthL is rounds l + 1.
In fromList at any schedule position p, lowerLeft gives the first
index. When plain is 12 the padding test is false. When plain is
13 it is equivalent to p = 6. Hence fromList equals Absorb.pair
at this position. Apply lowerPair and readPair as in foldLaw.
Both physical packets now equal stepL (LowerLeaf.layer l) tree.toNat
f d k es X. This establishes the next live node by turn_spec at
the physical hash. Listed.turn supplies the separate agreement
on the actual reference continuation.
