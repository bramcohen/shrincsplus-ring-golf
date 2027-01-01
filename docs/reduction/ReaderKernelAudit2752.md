# R.13.2.2 — posterior audit

Paper at 0193e4ac51, checking the cited Lean interface at 86ab626b84
and the paidBase repair in #573. All widths measured from those sources.
The counts below are exact.

**5.1–5.2 SOUND.** Write B = 2^256, n(o) for the decoder fibre size.
For n(o)>0 use reciprocal n(o) on the fibre, zero elsewhere. For an
empty fibre use the uniform law on all B words. Both normalize and
n(o) times the selector weight at w equals the indicator of dec w = o,
including the empty case. Product normalization and deleting zero-mass
indices preserve the joint law. Keep coin indices, even for equal tapes.

**5.3 SOUND.** Message splicing changes only low byte 3. Quarter
exchange preserves the quarter-masked table. In the normalized scan
use the mixed list for the leaves (the raw branch ignores the table)
and the ordinary kept scan for the rest. The latter reads tag zero.
Apply extra_scan_fixed with these two agreements. This proves the
needed equality of evaluations without asserting equality of full hashes.

**5.4 NOT SOUND as an exact application, SOUND after fixing the calls.**
At 86ab626b84 apply the proposed paidFocusedCalls to hb. The first
argument has type Calls D, whereas hb is a bank inclusion, and the
sign input is still missing. Even a well-typed arbitrary base need
not reproduce its own HT2 field: the definition replaces that field
by paidLayer. Use the fixed point paidBase hb input with the same
input throughout. For focused_replace choose extra false. A changed
message coordinate cannot be a chain endpoint (message tag 3) or a
member of a layer row or local owner row (no message row). Thus the
focused footprint is unchanged on the reads needed to compare decisions.
The argument does not cover arbitrary extra policies.

**5.5–5.6 SOUND conditionally.** At each location the forced selector
coordinate sums to one and every other coordinate sums independently
to one. Dead slots have exactly one option, none. At fixed h and raw,
each seed and salt pair therefore has probability reciprocal to the
product of their type cardinalities. This also justifies the joint
marginal in #579. Congruence follows by substitution of decisions,
carry and message words. It does not prove preservation of decisions
or carry under an arbitrary overlay.

**5.7–5.9 SOUND with the corrected calls.** At a fixed raw and coin
ticket pair, let C be the number of tables giving the requested bit,
T the number of tag tickets, N the number of decoder slots. Old count
is TN C by summing ticket weights (the prior sums to one by grouping
raw values by layout). Fresh count is T times the sum over seeds of
N divided by the seed-space size times C, since each fixed-seed
phiShift permutes tables. This works for both bits, including C = 0.
The reserved prefix gives the same Cartesian factor on both sides.
Use the transported table accessor for the tuple identity.

**5.10 SOUND for the stated quiet carry and actual start distribution.**
At each location with requested option o, summing the actual word
gives n(o)/B times the complete selector product by the first identity.
This is zero for impossible observations. After fixed-seed exchange,
the nonmessage coordinates fix the corresponding tag entries. The
dummy entries contribute exactly the missing message-coordinate
factor, restoring the full uniform table weight once. Actual message
coordinates supply the preceding option factors. Each start has
2^164 preimages, giving mass 2^(-92) independently per message.
Multiply by the raw prior, dummy key mass and coin-index mass.
The resulting tag weight times start and option laws uses slots at
some b, independent of the fallback b₀. The dead branch returns none
by construction. This is a count identity, not a comparison between
Wins and the decoder or between desk responses.
