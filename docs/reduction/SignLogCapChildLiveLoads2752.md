# Prepared execution for every compatible owner load

## Approach

Use the width and carry of SignLogCapChildSharedEntry2752.md.
Keep the reference bank returned by sharedOwner. Allow another
load to replace all its entries outside the live site range.
Construct the header directly from coverage of one-block queries.

## Range

At widths 16, 32 and 64 the live site counts are respectively
64, 128 and 256. At the largest width the condition on the
replacement load is pointwise equality everywhere. At either
smaller width the other entries can be assigned freely. The
machine reads no sites from the remaining part of the bank.

## Proof

The condition on the replacement is equality to the reference
bank at every index below four times the width. At each
installed search, compose this equality with the reference
bank's AtLoad equality. This proves AtLoad for the replacement.
Apply ofNamed with the replacement bank, the installed atom
answers and that bank's own tree hypotheses. In particular,
there is no need to transport the model tree, its order or
its success conditions across different banks. The reference
bank, carry and header are chosen before the replacement and
before the row replies.
