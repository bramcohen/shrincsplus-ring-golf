# Saved top fields from a common pair

W21.167 on 623a585a4 follows ReaderUpperAcross2752 §8. In SignerHeap
with open Signer.Scan and PathWire use

~~~lean
theorem topFields {x y : Paid} {d e w v : MachineState}
    (lx : Launch x d w) (ly : Launch y e v) (place : x.p = y.p)
    (eq : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) =
      evalWithAnswerFn y.h (fullPass (inputLeaves y.h y.sk))) :
    (HT3.nonceValue d x.p.2.2.2.val = HT3.nonceValue e y.p.2.2.2.val ∧
      HT3.label d x.p.2.2.2.val = HT3.label e y.p.2.2.2.val) ∧
    ∀ j, j < topCount (profile x.p) → topNode x.p d j = topNode y.p e j
~~~

Apply answer_root to x.top and transport the same pair by eq.
Use selectedData on both launches. At any slot in [2,824), commonSource
gives the same subtree, so both words agree by either constructor and
the two saved copies. At a leaf the up case is impossible. The low
case gives the same low half at offset 16, which suffices after zero
extension. Apply leaf_bounds at the common row and sibling_bounds
at depth zero for label, then at topCount minus (j+1) plus one for
each path word pair using top_count.
