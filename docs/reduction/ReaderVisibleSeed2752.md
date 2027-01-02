# R.12 — keeping the seed in a visible-history proof

Paper for the installed posterior at f490388a8905af3ce8f8badea8637b0502dc5871.
Widths and address tags below are measured from the definitions at that
revision. Counts are exact by finite summation. No timing or size claim.

## Specializing the selector of #662 to activeCount

Use one fixed input throughout, with the paidBase and normalized carry
of InstalledPosterior.kernel. Use the message-splice invariance of the
decisions and normalized carry from ReaderKernelAudit2752 §§5.3–4
(with the paidBase correction). This is a premise to discharge in Lean.
Keep the forward leaf, positive coin index and positive fibre selector
of §5.10 of Carbon3PosteriorKernelR13. In tagInputs2752 take sel at
each live leaf to be prodDraw of that selector draw (coin and fibre)
and the uniform draw on SeedWords. Write K for its cardinality. Every
seed has positive weight 1/K. Project away the extra component when
using the old game data and coin. This is a proof index only. No seed
is included in any wire reply.

On a row with raw table u, ordinary table h and decoder slot j, decode
at (u,h,j), obtaining (S,salt,sk,dummy,fib?). Put z = shift S h,
x = spliceMsg z dummy. On installedFresh return the live leaf with
raw u, dummy key sk, unit and table x, paired with the coin ticket's
index, the decoded fibre selector and **that same S**. On failure
return none. Take the observation to be the starts of salt and
H(l) = dec(h(msg l)), where dec is the kernel decoder at (u,h,S).
By splice invariance the usability test and decoder at the leaf are
the ones used here. A slot cannot decode a zero-weight payload since
its multiplicity is the common denominator times its weight. Thus on
success fib? is some fib and each forced coordinate is in its decoder
fibre. All the other coordinates are in positive support by the same
argument. The coin ticket witnesses positive index weight.

Fix a proposed tag b and observation (r,H) in activeCount. First sum
out the independent original tag tickets over **all** their indices.
Their normalized count is one. These tickets are distinct from the
proposal. Replace the normalized slot count at each (u,h) by the
kernel weight. Now S is fixed by b, so retain its prior factor 1/K.
For this fixed S, change variables from h to z by phiShiftEquiv.
This preserves uniform measure and every message entry. Outside the
message coordinates z is fixed by x. Inside them the independent dummy
is fixed by x. For B = 2^256, these two factors together give
B^(-|D|), exactly the table factor of the forward leaf.

Use the joint law of #662 on the remaining actual entries, one
per message location by injectivity. It gives the option mass times
the prior fibre selector mass, including options of empty fibre. The independent starts contribute 2^164 / 2^256 = 2^(-92)
per message. Including the unchanged raw, dummy key and coin factors
gives exactly the old live-tag mass times 1/K, times the start and
option probabilities at slots b. This is the enriched tag weight
times the required observation law. No sum over S remains. In the
separate installedFresh_same count one still sums over decoded seeds
at each original ticket. Conditioning that count on the proposed
seed would be unjustified.

## Recovering ordinary coordinates

Write M = msgCoordinates. For any table z and dummy d,

    shift S (spliceMsg z d) = spliceMsg (shift S z) d.

Indeed compare the two extended quarter-masked tables used by
deepZeros. Apply Installed.labels_eq. At every non-output non-seed
location the packet evaluated at the **old** labels has low byte
231 by the deep packet encoding. The splice touches only byte 3.
Masking either blanks the packet on both sides or preserves the
agreement, and extension outside D gives the same default. Hence
the labels agree and so do all the zeros used by cellSwap. That
involution fixes M pointwise by cellSwap_off_quarter, so it also
maps its complement into itself. Evaluating at a coordinate in M
and at one outside M proves the identity.

Apply the identity to x and use phiShift_involutive. The tag determines
shift S x = spliceMsg h dummy. Thus two members represented by rows
with equal proposed tags have equal ordinary tables off M, including
byte-3 queries outside the image. This uses the member projection to
the original h, not the shifted table. The extended hashes agree off M
as well. In particular padding (byte 255) satisfies PadCoordinate,
including the vacuous case outside D. FrameCoordinate follows directly
from the forced coordinate fib(l,H(l)) = h(msg l) and message membership
in D. For frame q = none use frame_eq to exclude q from M.

## Boundary of the result

For a nonempty family of such paid copies, paidPaths_of_coordinates
now leaves SignAt uniqueness and WordAt compatibility. At a fixed
visible word key it suffices for the optional rule before tape fallback
to agree. A common some gives uniqueness, and common none gives
each copy its own fallback, the second disjunct of Compatible.
Recovering h off M alone does not prove agreement of the rule, which
may use successful grants. Nor does it identify h(msg l) across
different H(l). These are gaps, as are the realization of the enriched
selector and the member projection in the installed construction.
