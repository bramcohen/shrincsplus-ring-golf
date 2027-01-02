# Which selected leaf data must transfer

Fix a usable row, a verifier packet p of width 119, first answer x
and repeat answer y. Write A for its paid record and F for the setup
frame. Suppose the selected node of A at p is LeafAnswer.node p.layer y.
Use the two path alternatives in Records.selected_order.

Off shared, choose one candidate R at F with no Exception for the
row's wholeRead. This choice is made once for all packets. It suffices
to prove the following implications for this R on actual paths.

* If the first read is exterior and a paid successor from A.slot p
  is the repeat query at x, then R.prescribed p.query = some x.toFin.
* If both reads are exterior in nonincreasing order then the node
  of R at p is some (LeafAnswer.node p.layer y).

Indeed a paid first read already gives the desired first disjunct.
For an exterior first read with paid successor, leaf_prescribed on A
and successor_match on the two steps give A.prescribed p.query =
some x.toFin. Transfer of this single value contradicts the first
exception test for R. With two exterior reads, a failure of strict
order forces the second test by node transfer. Thus the precise
residuals if the conclusion fails are a lost present prescription
in the mixed case or a lost present node in the reversed case.
No transfer of an absent slot, a first query identity, or the rest
of the hash is needed.

For cylinder extraction, suppose a successful record e matches v.
Agreement of v' with v only at j where e.1 j is some a suffices to
transfer e. For each such j, matching gives v j = a, hence v' j = a.
Apply matchedRecord_eq_some_iff in both directions. Any deterministic
projection of this record transfers. A projection reading additional
coordinates must separately justify agreement there. This is not
automatic from equality of frames.
