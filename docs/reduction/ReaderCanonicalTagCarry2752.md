# Compute the placed mark from canonical endpoint tags

For a snapshot and a seed, form the measured top input
`scanInput (tau …)` from the canonical endpoints in the shifted
ordinary table. Run the normalized top scan on that input using
the reference hash for the scan's replies. This computation uses
the measured endpoint tags directly.

The placed top-triples theorem identifies that input with the
triples of the placed mixed builder. The resulting top scan
program is therefore the same program used by
`TopReplay.normalized raw placed`. Every query on this scan
is an unclassified tree read, so its reference reply agrees
with its placed reply. Evaluating this common scan at the two
hashes gives the same optional top pair and hence the same mark.

This gives a candidate top carry for a placed-frame decoder:
keep the original measured row decisions and observed message
word, and use the mark computed from the canonical tag scan.
At a canonical frame through the first selected index, the
placed digest comparison then needs no extra mark agreement.
It still uses a fitted trial, a live frame, and activity wherever
the word selects a place.

This is an equality for the canonical-tag carry. To substitute
it in the existing posterior decoder requires either a proof
that its reference-builder carry agrees, or a corresponding
transport of the decoder law and retained footprint. The
placed equality alone does not establish that substitution.
