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

## The seven links and the half index

Use an answer function a on Atom, concretely z after the fixed cell
embedding. Define U(row,site,k,x) to be menuDec of the answer at the
unary atom with degree k, nonce zero, first endpoint x and second
endpoint zero. Define finish(x) by applying U successively at 6 down
to 0. The composition acts on a single endpoint and has no parameter
for the capture digit.

Invert one successful unaryStep. Its only success branch has a
successful child list and the output is exactly its map under the
new site. Apply this seven times, inverting the outer site first.
The left projection of each addSite is the previous embedding and
the right projection is the unary atom. Thus for a Named.finish
embedding and any fixed injection of atoms, the base evaluation
succeeds and its list mapped under finish is the final list.

For a quarter site j, invert singleTip after the seven links.
Its five values are indexed by nonce in Fin 5. Each is menuDec at
ring row one, site j, degree seven, the given nonce and the two input
loads, followed by finish at row one. For a half site j, invert its
seven links and then square_inv with both child bounds five.
Apply the quarter formula to the children at 2j and 2j+1 and cancel
List.ofFn. The queue prefix of length halves w is List.ofFn of
tickets w. Indeed its length is halves w by queue_length and the
width cases, and its entry at any index is definitionally the ticket
after dropping the take proof. Map the paired read and then finish
through ofFn. This identifies the endpoint at every half index as
the degree-seven, zero-nonce ring read at row zero on the two indexed
quarter values followed by finish at row zero.

Apply the same prefix argument with rootLength and rootTickets at
the tip. Use congruence of the Named.run projection under transport
of its interval index. That projection has no dependency on the
interval, so substitution of the equality proves this congruence.
This avoids treating the arithmetic casts in tipAt as definitional.
The tip result consists of the two explicit half functions, injection
of the selected pair, and the ofFn list of labelDec on the tip atoms.
