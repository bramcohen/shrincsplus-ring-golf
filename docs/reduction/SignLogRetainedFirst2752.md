# First merge from the selected tip

Define r.tipCell l to be the packed selected child at level zero of
the retained lower pair list, using the first state of that stage.
For the three lower layers the statement is

    theorem KeptHead.firstLower (head : KeptHead r) (l : Layer) :
        let q := wireIndex l
        Verifier.TreeHead.result x.h (profileIndex r.a) q (leafWord r.a q)
          (Verifier.DrawEntry.tree r.a q) (r.tipCell l)
          (BitVec.ofNat 128 (labels r.pr q)) = r.nodes q.succ 0

At level zero labels is the natural sibling value of this very pair.
Casting gives the second packed child. Apply the ordering lemma with
shift zero and routeWord to recover the left and right operands.

Archive.selectedParent at j = 0 uses W 1. By routeFrame its index
relative to the origin is R/2 and its level is B-D, hence shallow.
The low 16 bits are 512 + 4096 times the layer number. Since R < 1024
and shallow ≤ 1, the two shifts by 16 and 28 occupy disjoint fields.
Their bitwise OR with the low bits is thus the sum, below 2^40.
This is precisely mergeHeader with kind 2 and step zero. The tree
word equality follows as for the repeating merges. Apply mergeCircuit.

The only remaining first-merge equation for each lower layer is now
that the packet made from the three column endpoints returns the
selected tip value. This does not follow just from the sibling label.
