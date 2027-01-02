# Shared keygen tie budget

CERT.2.1 on integration-0101
`752b4c1cabb80f68be7993ab50bab8ba8622f7c9` packages the same
tie and budget as the existing `KeygenTie.keyEvidence`.

Choose `b := budgetOf (tie 0)`. The outer inequality is
`tie_fits 0`. For each secret key `sk`, choose `T := tie sk`.
The definition of `budgetOf` uses only the numeric fields of
the tie, all of which are independent of `sk` after unfolding
`tie`. Thus `budgetOf T = b` is reflexive. The final
step inequality is `tie_hm sk` with the same association of
the sums. The resulting existential has no open premises.
