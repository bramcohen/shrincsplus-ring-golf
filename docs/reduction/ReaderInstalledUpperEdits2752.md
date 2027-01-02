# Edits from upper winners (R.13.6.2.u7 and u9)

The finite argument is in `ReaderUpperEditCount2752`. The installed reader application
is separate work on the integration branch.

## Approach

Group by upper offer before comparison. A winning row needs a reversible
edit to each possible input in its class. No edit is required from a
losing row. The witness of an edit can vary between offers.

## Estimate

Measured by reading Uniform2752ReaderInputLaw and Uniform2752ReaderWordLaw,
an upper start has 131 · 2^121 − 33 field values and at most one winning
value per group. An interior step has 2^256 words and at most 2^256 · rateC
accepted words. The respective exact charges are rateP0 and rateC.

## Worked argument

The current query and history are determined by the run. The offered
operand is a function of the query on that row. Thus preserving the
offer preserves the key with constant extra observation. Every row
in the fibre pays the same charge, even if it loses.

Fix a fibre containing a hit. Send a winning row paired with a replacement
input to the edited row paired with the old input. The old input need
only be recoverable as an accepted value on winning rows. A left inverse
on these pairs proves the cardinality inequality. Divide by the positive
input cardinality and apply the interior word bound or the singleton
field bound. On a fibre with no hit use nonnegativity. Sum over fibres,
steps and the replicated halves as in the existing upper estimate.

Concrete edits, including recovery and the accepted old input on winners,
are gaps. No uniformity hypothesis is used in this count.

## Independent count

ReaderUpperEditCount2752 gives the product injection for any nonempty
finite input type A and any accepted set of size at most |A| times the
price. Specializing A and the accepted set as above gives both upper
cases. The finite argument uses no machine-specific declarations.
