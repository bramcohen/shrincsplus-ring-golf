# Exact criterion for the installed HT cutoff supply

The outstanding `CERT.3.2.7.0.u6` application of
`SignLogCapMomentHTFrameBudgetLayout2752.ht_clock_of_supplied_joins`
needs `FrameCutoffSupply l M sh rho j T`. This note identifies the exact
extra condition on a completed residue tree. It is an implication about
fixed data, before averaging over answers.

At every join of `sh`, write its residue tape as `rho_j : Tape C_j
(Fin (max 1 m_j))`, where `m_j = modulus l j`, and write
`s_j = reach rho_j T_j`. Assume the two installed child catalogues have
at least `C_j` records and that their first `C_j` records, projected by
`shadeFin m_j`, equal `left rho_j` and `right rho_j`. Also assume
`0 < m_j ≤ 512`. Make these assumptions recursively at every join,
using the actual child frame numbers. Call this **prefix agreement**.

Define `IdealSupply sh rho T` recursively. It is true at a leaf. At a
join with children `a,b`, tape `rho_j`, and budget `T`, it requires

```text
T ≤ (disc same (left rho_j) (right rho_j) (2*C_j)).length,
IdealSupply a rho_left  ((reach rho_j T + 1)/2),
IdealSupply b rho_right (reach rho_j T / 2).
```

Under prefix agreement at all joins, the exact statement is

```text
FrameCutoffSupply l M sh rho j T ↔ IdealSupply sh rho T.
```

For the forward direction, take a join. `reach rho_j T ≤ 2*C_j` by
`stop_bound`. `catalogue_disc_length` identifies the installed discovery
count at this cutoff with the residue discovery count there. The first
field of `FrameCutoffSupply` therefore says that the residue count at
`s_j` is at least `T`. Discovery counts are monotone in the cutoff by
`disc_prefix`, so the count at `2*C_j` is also at least `T`. Apply the
induction hypothesis to the two child fields.

For the reverse direction, the full-square inequality and
`reach_supplies` give `T` discoveries by the cutoff `s_j`. Prefix
agreement and `catalogue_disc_length` transfer that inequality to
`((line l M j).past s_j).length`. Apply the induction hypothesis to
the two child fields. This is exactly the conjunction in
`FrameCutoffSupply`. The leaf case is immediate in both directions.

The full-square condition cannot be dropped. Take a single join with
`C=1`, modulus `m=2`, left tape `[0]`, right tape `[1]`, and demand
`T=1`. Equality of residues never occurs, so the discovery count at
`2*C=2` is zero. The stopping clock reaches the end and the cutoff
does not supply one match. The child catalogue lists can match these
tapes exactly, yet `FrameCutoffSupply` is false. This is a counterexample
to deriving supply from prefix agreement alone.

For the installed HT model, the missing theorem must therefore show
`IdealSupply` for the completed slot words on the relevant good event,
at the recursively assigned budgets. `upperCompleted_catalogue` gives
the root order prefix, and `installed_model_word_at` identifies slot
blocks, but neither states this all-frame discovery condition. Once it
is supplied, `catalogue_side_projection`,
`catalogue_reach_supplies`, and `ht_clock_of_supplied_joins` assemble
the physical catalogue clock without a further probabilistic step.
