# Carrier correction to ReaderLinkPrepared2752

The installed carrier is not LocalPool (Rows T a D R) D N. It
also contains a spare free-cell coordinate. Even with singleton
rows, tables and suffix, two spare choices give two points instead
of one. The previous grid application therefore has a type mismatch.

Compose Template.flatten with the rearrangement
((e,z,d),s) ↦ ((e,s),z,d). Use LocalPool (Rows T a D R × P.spare)
D N. This is a bijection with inverse given by the reverse
rearrangement and flatten.symm. Transport sums by Equiv.sum_comp
and cardinalities by Fintype.card_congr. Keep s fixed in each
exterior. Usability is eligibility of e.

At an eligible exterior ((e,s),z) and halves i,j, put u = (e,h)
and g = fullGate (P.gate u i j) (swapCells z (P.decode i j u s).2).2.
Use g, P.tree u, P.labels u, fixed records supplied at u,i,j,
and the constant background g.T for Preparation. These are exactly
the gate, command, labels and table of Template.expanded at the
inverse point, for every d. By hd and hk its destination is
Draw.oracle, and its service is gridServiceP. Thus the link event
pulled back to the carrier uses the installed service without
assuming that different spare coordinates have the same oracle.

Apply Preparation.bound and transport it to the installed carrier.
Combine with grid_issue_residuals there. The named record provider
is still needed to identify the examined packets and selected nodes
of the final policy.
