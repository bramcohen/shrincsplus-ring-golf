# R.12 — exact residual count for the row-7 machine premises

Source measurement at f490388a8905af3ce8f8badea8637b0502dc5871,
ReaderRow7Suffix2752.remainingReaderHypotheses_of_row7_winner.
Constants are read from that signature, Uniform2752CoupledService,
Windows93, ReaderPath2752, ReaderResidual2752 and
Uniform2752ReaderIncidence. All counts below are exact by derivation.

Fix everything through famA, the target sets L and their bid and
capacity proofs, h_fresh_some and h_step_count. This result concerns
existence of the remaining event predicates and their proofs for
**this constructor after the carrier correction below**. It makes no necessity claim for other routes
to the certificate.

Write n = Q − 6, B = 2^256, c = ceil(2^64 / 131). The lower bound
Q ≥ 380724 implies n ≥ 2. Let Ω = S.P.space n.

## Carrier correction

At the cited revision and 67b2aa14, the displayed hUsE and hcovL in
ReaderInstalledSuffixBill2752 and ReaderRow7Suffix2752 use the tuple
(row,table,d) where an element of Ω is expected. The tuple belongs to
LocalPool. In SignLogInstalledGridCarrier2752, Template.expanded uses
Carrier and Template.flatten maps Ω to LocalPool × S.P.spare. The
spare index cannot be dropped. This is a source-level mismatch.

For the block version set E₀ = (Rows × Tables D) × S.P.spare,
using the same Rows type as in the displayed UsE. Use the equivalence

    Φ(e,d) = (S.P.flatten n).symm ((e.1.1,e.1.2,d),e.2).

Its inverse unpacks flatten and regroups the same coordinates.
Replace UsE's domain by E₀ and use Φ(e,d) in hUsE and Φ(e.val,d)
in hcovL. Apply ReaderPopSuppliers2752.hL_pop_of_preExchange with
Φ directly in place of hL_pop_of_localPool. Equivalently use the
right-associated Rows × Tables D × P.spare of tapeEquiv and
hL_pop_of_template in ReaderPopGate47_2752 with eligibility of
the first coordinate. In each block fix e
and both halves a',s'. Vary only d : Tp n, so ω = Φ(e,d) and
i = (ω,a',s'). There are B^n possible d.

## Two predicates independent of the event choices

Define O(i) to mean that ω is usable and, with that witness,
w.Keep, no IGen, no gridIEP before n, real = Run through n, and
¬w.I all hold in the notation of h_machine. Usability proofs are
immaterial by proof irrelevance.

**There is no further machine-witness test.** At arbitrary arguments
a Machine proof f and Installed proof u imply the event parameter
E of Installed. The whole argument in the opens of localRun is

    obtain ⟨⟨S⟩, ev⟩ := localRun f u
    exact ev (Wide.Scan2754P.event_of_Steps _ _ _ S)

Indeed localRun in ReaderVerifierRelease2752 gives nonempty StepsAt
and the implication from the event at those very arguments to E.
Uniform2752DescentAssembly.event_of_Steps supplies that event.
In particular Machine and Installed False are incompatible for
every choice of g, r, T and the other existential variables.

Consequently h_machine is equivalent to the pointwise inclusion
O ⊆ L_ev ∪ η_ev. Forward, if neither event holds, h_machine gives
a machine and a nonempty installed witness. Eliminate the latter
in Prop and deduce η_ev by the preceding argument, a contradiction.
Backward, the antecedents give O and exclude both events. Eliminate
that contradiction into the required existential. This equivalence
leaves the entire burden of proving the inclusion. It does not
grant either event for free.

One can also consume the inclusion directly at relChoice of
ReaderInstalledSuffixBill2752. Choose the pair ([],0). For StepsOff
the supplied premises give O and exclude both events, again
contradicting inclusion. For the implication from the empty-list
event use event_nil as in release_pair. Thus this intermediate
route does not need to construct a verifier witness once inclusion
has been established.

## Eliminate the replay test on installed winner rows

With IssuedEvidence for these same rows, O equals usability together
with w.Clear and ¬w.I. Equivalently replace ¬w.I in this last
conjunction by activity at every service sign before w.N.

Use directScan and SignedRow.grid to get OnDraw as in installedHIL.
Rewrite size, seed, service, tree, labels and event. The Keep,
no-generation and no-input premises of O become exactly w.Clear.
For replay compare the two real walks by scopeWalk at each index
using OnDraw.domain. The required agreement between gridDestP and
w.h on D follows from OnDraw.hash, Draw.lastTable and usability,
as in installedHIL. In particular do not equate the hashes everywhere.

The forward direction now drops replay. For the reverse direction
suppose w.Clear and ¬w.I. Induct up to w.N maintaining w.Agree at
all indices through the current step and activity at every strictly
earlier sign. Agreement at zero is definitional. At a sign, if
inactive, use the current agreement, earlier activity, the input
exclusion of Clear and Trial.fits to build ILaunch at this index.
Trial.hIL contradicts ¬w.I. Thus the sign is active and
ReaderInstalledRunGrid2752.advance with IssuedEvidence gives next
agreement. At a nonsign use trialOther unless freshAt holds.
In that case apply trialFresh with drawCoupled. Clear excludes w.E
at this index and gen_list applied to a seedAt witness would give
IGen, also excluded. This proves replay and all the activity claims.
Conversely all signs active rules out First and hence w.I directly.
The induction only needs the installed advance lemma in the sign
branch. For the winner specialization use issuedEvidence_winner.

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

**Necessity.** On O the inclusion gives L_ev or η_ev. The latter
implies C by h_vis_mark. Every residual tape therefore has L_ev and
its e satisfies UsE by hUsE. If there is no usable tape the residual
is empty. Otherwise use hcovL for this same e and halves, then the
finite union bound and the individual capacities just calculated.

**Sufficiency.** Put UsE := True everywhere and take

    η_ev(i) := O(i) ∧ C(i)
    L_ev(i) := O(i) ∧ ¬C(i).

Both vanish off usability. The mark implication follows immediately.
The inclusion follows by cases on C, hence h_machine follows too.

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

## Smaller interface using the global count

One can instead replace the entire UsE through hpairL group by the
actual hL_pop field of Uniform2752ReaderInputs2752, and pass it
straight through at ReaderInstalledSuffixBill2752's assembly. This
avoids the carrier mismatch and the five auxiliary fields UsE,
hUsE, hL_off, Nonterm and PairEv as well as their cover and counts.
For this version the exact test is simply

    #{i in Ω × Half × Half | O(i) ∧ ¬C(i)} ≤ 6 n |Ω|.

Indeed the two Half factors have product 2^256, cancelling floorQ².
The same necessity argument gives pointwise inclusion in L_ev.
For sufficiency choose the same η_ev and L_ev. The displayed count
is precisely hL_pop for that L_ev. No per-block hypothesis is
needed. This changes the intermediate constructor only and preserves
the downstream population bound.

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
proved superset, for instance the usable Keep event with no IGen
or gridIEP. The concrete residual bound, replay for the
step count and the underlying installed data remain gaps. The
criterion by itself supplies no estimate of their success.
