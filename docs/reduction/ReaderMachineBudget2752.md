# R.12 — exact residual count for the row-7 machine premises

Source measurement at f490388a8905af3ce8f8badea8637b0502dc5871,
ReaderRow7Suffix2752.remainingReaderHypotheses_of_row7_winner.
Constants are read from that signature, Uniform2752CoupledService,
Windows93, ReaderPath2752, ReaderResidual2752 and
Uniform2752ReaderIncidence. All counts below are exact by derivation.

Fix everything through famA, the target sets L and their bid and
capacity proofs, h_fresh_some and h_step_count. This result concerns
existence of the remaining event predicates and their proofs for
**this constructor**. It makes no necessity claim for other routes
to the certificate.

Write n = Q − 6, B = 2^256, c = ceil(2^64 / 131). The lower bound
Q ≥ 380724 implies n ≥ 2. In each block fix the outer e from UsE
and the two halves a', s'. Vary only d : Tp n, so ω = (e.1,e.2,d)
and i = (ω,a',s'). Here e denotes the underlying value before any
UsE restriction. There are B^n possible d.

## Two predicates independent of the event choices

Define O(i) to mean that ω is usable and, with that witness, all
of the following hold in the notation of h_machine.

* w.Keep, no IGen, no gridIEP before n, real = Run through n, and
  ¬w.I.
* There is **no** witness of the displayed existential conclusion
  of h_machine with the event argument of Installed set to False.

Keep the full existential, including the freedom to choose g,r,T.
In particular failure of one proposed witness is insufficient.
Usability proofs are immaterial by proof irrelevance.

Define C(i) to mean that for every b₀,b with gridTag i = some b,
the conclusion of h_vis_mark holds. Use that game's terminal signal
or a j in its row7FreeSet whose actual suffix word belongs to L at
the specified tag and snapVisibleKey. Take the universal quantifier
outside this disjunction. Different games can use different j.
This predicate is defined even off the usable set.

## Criterion

For **each** block require

    #{d | O(i) ∧ ¬C(i)} ≤ n A + choose(n,2) P

where

    A = B^(n−1)
    P = B^(n−2) (4 c 2^71 + 15 · 2^128 + 18).

This is necessary and sufficient for η_ev, L_ev, UsE, Nonterm,
PairEv and all their listed obligations with the fixed data above.

First, the exact hntL bound is floorQ² B^n = A. For hpairL,

    h2_2752 + 3 h3_2752
      = 4 c / 2^185 + 15 / 2^128 + 18 / 2^256.

Multiplying by A gives P. Both are integers, so there is no rounding
in passing between sums of rational indicators and cardinalities.
There are n single indices and choose(n,2) strictly increasing pairs.

**Necessity.** On O, if both L_ev and η_ev are false, h_machine
applies. Rewrite its Installed event by propext using ¬η_ev to get
the forbidden False witness. Thus O implies L_ev or η_ev. The latter
implies C by h_vis_mark. Every residual tape therefore has L_ev and
its e satisfies UsE by hUsE. If there is no usable tape the residual
is empty. Otherwise use hcovL for this same e and halves, then the
finite union bound and the individual capacities just calculated.

**Sufficiency.** Put UsE := True everywhere and take

    η_ev(i) := O(i) ∧ C(i)
    L_ev(i) := O(i) ∧ ¬C(i).

Both vanish off usability. The mark implication follows immediately.
Given the antecedents of h_machine, neither event holds, so O is
false. Its other conjuncts are supplied, hence by classical logic
there is a False witness. Change its event parameter back by propext
using the supplied ¬η_ev. No monotonicity of Installed is required.

In each block inject its residual tape subtype into the disjoint sum

    (Fin n × Fin A) ⊕ ({(v,u) : Fin n × Fin n // v < u} × Fin P).

Such an injection exists by the criterion and finite cardinality.
Choose one per block. Nonterm at j means a residual tape maps to
the left side with first index j. PairEv at v,u means it maps to
the right side with that pair, false for v ≥ u. Every residual
tape is covered. On a fixed index the last coordinate is injective
by the original injection, proving the respective bounds. The
constructor imposes no condition that the index select a particular
transition of the tape. An interface imposing such a condition would
need a separate proof.

## Using the count

With empty targets it suffices to count the O tapes having at least
one applicable nonsignalling game. More generally in the clause
description of ReaderC2Count2752, attach all nonsignalling clauses
of one O tape to that **one** tape in its block. A tape counts once
if any of its clauses is missed. A clause with no vertices forces
that tape into the residual. For a family of target choices with
common walks, signals and O, one may equivalently discard at most
the stated number of tapes in each block and hit every clause of
every remaining O tape with shared targets. If merging duplicate
clauses retain the incident tapes and their blocks. A single missed
clause can cost many tapes. Each visible key still permits only
2^71 ceil(2^64 / 135) distinct words by physicalCap 7.

For a sufficient proof one can replace O in the count by any
proved superset, for instance failure of a specific construction
on the antecedents. The concrete residual bound, replay for the
step count and the underlying installed data remain gaps. The
criterion by itself supplies no estimate of their success.
