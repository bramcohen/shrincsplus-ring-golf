# R3o. Inverting a physical tip and its two square joins

Continuation of [R3oOwner](R3oOwner2752.md) §3, on the prepared branch.
Fix a table z, a width w and any injection e from TipPorts into the
table. The injection is chosen before reading z. The R1 input remains
Basis.exterior, namely the permutation rho p x depends only on entries
of F p outside the image of block p. Header.draw uses payload directly.
Thus Basis.draw_response needs no change of index when paired with
Orders.pack, which uses the inverse of payload. A split indexed instead
by four little-endian words would need a separate permutation.

## A reusable square lemma

Let K be a kit of endpoints with both shape bounds m, and let n be
the join cap. For an embedding of its two children and their product
site, suppose physical evaluation of square K n dec low succeeds at xs.
Then there are injections l,r from Fin m to Endpoint with the two child
evaluations equal to some (List.ofFn l) and some (List.ofFn r). In order,

    xs = ((disc true (finRange m) (finRange m) (2*m)).take n).map
      (fun ij => dec (z (rhs e (l ij.1,r ij.2))))

Here true denotes the binary predicate accepting every pair.

First invert the match in joinNode. Either missing child forces none.
In the remaining case the failing output guard also forces none, leaving
exact equality with its mapped prefix. For each child use phys_spec
and Fits to get nodup and length m. Abstract the list before substituting
its length for m, then choose List.get. The list is recovered by ofFn_get
and nodup_ofFn gives injectivity. The stop index is min (2*m) (2*m+1).
Write ofFn as map over finRange, apply Wire.discovered and move take
through map. Compose the two maps. This argument also handles n smaller
than the square and m zero without any positive-length premise.

## Applying it to the tip

Invert the outer Option.map of shrink, then instantiate the square
lemma with K = half (halves w), m = halves w, n = rootCount w and
dec = wideDec. Both shape bounds reduce to m through the seven unary
steps. The list on the right is the rootQueue prefix with decoder
shrink after wideDec, hence labelDec by shrink_widen. For tickets i,j,
equality of the selected endpoint pairs implies equality of both
indices by the two child injections. Apply rootTickets.injective to
the resulting equality of index pairs. The ROM readback uses these
same indexed tickets. No equality of captured marks is required.
The two lists and injectivity are conditional on physical success,
so this construction makes no claim of uniqueness on a constant tape.
