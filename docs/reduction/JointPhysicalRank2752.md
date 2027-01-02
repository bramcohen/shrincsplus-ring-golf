# Rank atoms on the physical tapes (extraction and local rows)

Fix b : Fin 11, t = 4*b, and for each u in B(t) a padded
four-bit disagreement word as in JointTokenLive. At j : Fin 4
write s=t+j. Use digit b of splitRanks for each actual helper
and the single shared target digit. Then

    (physicalMask k a r b).val.testBit j = true
      ↔ ∀ u, (rankAtom b target (digit (label u))
                  (start u) (word u)).1.val.testBit j = true.

For a given token, rankBit is true iff the token is absent at
s or it is present and its disagreement bit is zero and helper
rank is strictly below target rank. Use liveCenter, Padded and
ordinaryAt. The result is exactly the negation of Resolves at
that label. For an arbitrary resolving helper outside the token
domain one would have a center at s outside B(t), impossible
by balance up to j and inclusion of the prefix arrival union in
the four-date union. Therefore universal quantification over
tokens suffices. Apply physicalBit and unfold unresolved.

The second coordinate of the same rank atom equals one iff
that label is a center at t+4 by liveCenter. Both identifications
hold for every padded completion. In particular they do not
charge the bits of a token before entry or after its first exit.
