# Mark preservation under active row refresh

The marked gate reads only key words. They belong to the locked common set,
so painting the unlocked coordinates cannot change its value. No row
substitution can change a key word either, by the definition of the row.
Finally the prefix hash differs from the extended table only on message
queries, which are disjoint from the key words.

Apply these equalities to each query of the marked gate by induction.
This retains the successful root hypothesis under every installed answer
vector, including those unrelated to the original draw. The check covers
the possible domain-membership and replacement bits for a key word.
