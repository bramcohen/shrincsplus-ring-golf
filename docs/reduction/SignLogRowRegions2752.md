# Common inputs and row regions for the logged visit

## Approach

Use the row classifier and four address projections. Reserve every
key word in the common region even if a classifier labels it as a
row. Also reserve the unclassified nonmessage inputs there. This
choice includes the key-dependent startup computation without
charging a key word to a fresh row.

## Estimate

Removing common words from a draw region does not affect the judge
sites, which are non-key words. The proof below is structural and
uses no numerical loss.

## Proof

A common word cannot also be a classified non-key word. The stage rank
of a classified address determines its index. Address equality at a
fixed index is precisely sharing that address. Seed and message words
are not assigned to a row, as the tag and offer decoders show. The
key-word separation theorem ensures the common set contains no message.
