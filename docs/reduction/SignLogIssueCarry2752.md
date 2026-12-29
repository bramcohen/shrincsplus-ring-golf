# Reading the same carry from two physical paths

## Approach

Compare the path inputs only at the records used by descent. The root
pair fixes the first two pointers. Each next choice reads the link word
of a single child. Once at depth zero, the unchosen sibling supplies the
two limbs of the label.

## Estimate

A path has at most nine descent links. Two further words suffice for the
label, so the memory comparison needs at most eleven word reads in
addition to the root pointers.

## Proof

Induction downward from the top pair identifies the pairs by rewriting
the link at each chosen child. The common sibling then identifies the
label and its residue. The two output paths may use different cursors and
different physical output states. This proves target equality and reduces
the selected leaf obligation to the root pair, link and limb comparisons.
