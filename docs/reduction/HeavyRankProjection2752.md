# Projection of the simultaneous rank average

Freeze the core tapes and any choices of label orders made independently
of the ranks. In block z let J z index one target and all its participant
positions, and let e z embed these positions in the joint label type I.
The index set may change with z. For physical orders take I = Unit ⊕ Fin q,
J z = Unit ⊕ Positions, and map the helper summand via the ordering of
HeavyStarts followed by subtype inclusion. The target is the unique
left summand. Thus no label repeats within one block. There is no such
restriction across blocks.

Write Y for a full strip of rank indices and X for a second array
with coordinates (z,j) on J z, each in Fin (radix z). Simultaneously
exchange Y(z,e z j) and X(z,j), fixing all other coordinates. This is
an involution by the single-column exchange identity at each z.
Insert a uniform independent X and change variables by this involution.
The restriction of the new Y is exactly the old X. Averaging any
function of the restriction alone therefore gives its average on X.
More generally if a function of full strips is bounded by such a
function, the same bound holds after averaging. In particular retain
a maximum over the completions of the projected indices if necessary.
This avoids claiming that the original gate ignores outside ranks.

By the cardinalities of dependent products and function types the
denominator of the projected mean is the product of N_z raised to
the cardinality of J z. For a forced witness in each marked block
that exponent is 1+C_z+m_z by slot_count. The selected coordinates
of drawAll on actual tickets are definitionally their blockRank
values. For ranks occurring in the column envelope this identification
uses its defining equality on the full strip. Thus projection does
not require choosing a maximizing ticket uniformly across strips.
