# Reading only the selected model path

## Approach

Provide the two return registers, link words and label limbs along one
known path. The path may be the model's selected descent. Avoid a premise
quantified over all physical witnesses of the picked relation.

## Estimate

One link per level and two limbs suffice. No comparison of other heap
cells or of the complete memories is needed.

## Proof

Match the root pairs through the return registers. Apply the descent
lemma in the direction from the known path to an arbitrary physical
witness. Its pair equalities identify each chosen child address and the
sibling address at level zero. Rewrite the addresses and reverse the
word equalities. This gives the universal condition in the return theorem.

For the separate HT3 return argument used by
`SignLogHT3SelectedRoots2752.lean`, see
[Original HT3 subtrees](SignLogHT3SelectedRoots2752.md).
