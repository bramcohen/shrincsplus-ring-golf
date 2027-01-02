# Preserve the picked trees through first-pass success

W21.163 on 3d50fb2ac, ReaderUpperAcross2752 §6. In SignerHeap use
the same statements as root_indexed and first_indexed, with the
additional postcondition in the picked case expressed by

~~~lean
def TreeExtra (t : MachineState) : Outcome → Prop
  | .retry x => HalfIndexed 1 rootShapes.1 rootShapes.2 x
  | .picked a c => Extra t (.picked a c) ∧ atPair t (a,c)
~~~

Keep the two retry outcomes of root_indexed unchanged. On a pick,
the same queue head p determines both subtrees after rewriting
decide1. Apply atPick to the left and right representations with
ix.1 and ix.2.1 from the fill invariant and p1,p2 from the hit.
Rewrite their top indices by k.tl and k.tr, then use t17,t18 for
the two root pointers. The final setPC preserves memory and both
registers. The specialization to the initial half uses Indexed for
the empty trees as before.
