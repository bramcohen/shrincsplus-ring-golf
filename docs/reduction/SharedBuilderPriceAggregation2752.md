# Aggregate local prices over the builder transcripts

Fix the observed cylinder `C`. Its realized common builder transcripts
index a finite disjoint partition with refined cylinders `P_a`. Let `pass`
be the shared-stage pass predicate and let `cost` be its actual compression
charge. The local good predicate `G_a` may depend on the builder transcript.
Define `G(g)` to mean that `g` lies in some `P_a` and satisfies `G_a(g)`.
On `P_a`, uniqueness of the transcript gives `G(g) ↔ G_a(g)`.

For a real-valued integrand `F`, the expectation of `F` restricted to `C`
is the sum of its restrictions to `P_a`. If the restriction to each `P_a`
is at most a fixed scalar times the mass of `P_a`, sum the inequalities.
The same disjoint decomposition applied to the constant one gives the
mass of `C` on the right. No independence of the builder transcript and
search outcomes is needed for this step.

Apply this separately to the ordinary weighted pass integrand
`1_(pass ∧ G) R^cost`, the defect pass indicator `1_(pass ∧ ¬G)`, and the
failure indicator `1_(¬pass)`. On a local cylinder these are the three
corresponding integrands using `G_a`. This produces a single `G` and the
three observed-cylinder inequalities expected by the installed shared HT
price interface. The hypotheses are the price estimates on each refined
cylinder, with the same coefficients across the partition.
