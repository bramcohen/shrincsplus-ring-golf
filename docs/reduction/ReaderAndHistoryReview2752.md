# Three paper audits

I checked the reader notes on 6da5f6be81, the ReaderResidual2752
interfaces at 23348c9ae and InteriorHistory2752 §7 at 63ee977651.
These verdicts concern the paper implications under their cited
inputs. I did not run Lean.

## ReaderIndexedPackets2752 — verified

The actual half-open class intervals of Uniform2752ReaderPlaceLayers
are as follows. The last column excludes its endpoint.

| Layer | Trees | Leaves per tree | Steps per leaf | Start | End |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | 1 | 412 | 923 | 0 | 380276 |
| 2 | 412 | 512 | 1113 | 380276 | 235160948 |
| 1 | 210944 | 992 | 924 | 235160948 | 193588118900 |
| 0 | 216006656 | 512 | 1113 | 193588118900 | 123286277080436 |

In layer 3 the offsets are 0 and 42c−1 for positive c, giving
41+21·42 steps. Layers 2 and 0 have 21·53 each and layer 1
has 22·42. I enumerated each within-leaf interval and checked the
index against the running count. Division by the two positive
strides recovers tree and leaf, so the table proves coverage and
uniqueness including the unused HT0 positions.

For seenClass one must retain the k<total conjunct. The default
stepL 3 0 0 0 0 [] 0 itself has class zero. Out of range the same
default occurs in both definitions but is no witness of membership.
Within range, ordered_get identifies the only possible filtered
index. At a head of chainL, membership in the enclosing list is
known by queryList_bind before using the reply hypothesis. At the
successor the actual continuation therefore has the specified X.
The terminal singleton supplies getLastD without a default, and
chainsLs appends exactly this node. Carry the coefficients only
when another leaf remains in the current group. The last group
sizes in layer order 3,2,1,0 are 4,8,8,8, so the corresponding
PRF counts are 5,9,9,9 even at zero answers.

The zero-table field of ofProgram is kth on that same execution.
Off-class PRF requests survive placement and all_placed supplies
the in-range word hypothesis. Thus physical and edited both follow
from trace. No unused classified cell is required for edited.
An image invocation still needs its separate evaluation comparison.

## ReaderProjectedMarkers2752 — verified under the R9 inputs

For splitDeleted the inverse uses the index in the cell at the two
actual projections. Replica indices need agree only after those
projections agree. The application uses the unconditional destination
multiplicity at fixed retained data. Conditioning on usable or
successful copies would invalidate the replacement argument.

There are two different inductions. The real prefix uses the witness
with Clear, owner determinism and first launch, and excludes all
deleted reads up to the call instruction. The first disjunct of
Uniform2752CoupledQuarter.QData.Hit checks the missing first operand
and its value, with no nonce condition. The service comparison instead
relates the new copy to its own real execution. At a fresh ask,
Coupled requires agreement at the current index, no cached entry,
no genuine seed and no input event there. Clear on the witness
eliminates the common events by replay. For a middle query at the
changed place, split on the new hit before invoking Coupled. This
does not transport the witness's hidden bits or require Clear for
the new copy. This step depends on the stated gate, writer, rebase
and public replay hypotheses. The abstract through and untilHit
lemmas alone would not establish them.

For kc_unusable_le use real sign and launch ordinals. For kc_usable_le
take S to be the subtype of marked agreeing sign times. On each
fibre of signOf the injection into Fin 26 gives fib26. If i<k and
two pad intervals overlap then k−Pad ≤ i < k, contradicting
sign/star separation at i. Lost times inject because place is a
function. Hence the dependent types give both required slots and
26·119808=3115008. In hI_of_vp_fibers use the witness to establish
the marker throughout the retained fibre and the full repeat event
for Ip. Its measure bound applies to all completions.

I checked the finite estimates independently. Write f=2^−128,
B=2^20, C=2^31 f, N=131·2^121. The reverse preimage iteration
uses 65^15 < 2·64^15 and
(1+2^−56)·128/127 < 65/64. Its final exponential tail is bounded
by exp(1/128−4096). For the capped collision statistic subtract
the same constant diagonal before and after capping. At occupancy
2048 both masses are still at most C. For one changed input the
bound is 2C(uᵢ+wᵢ). Its maximum is 2^53 f² and the sum of these
bounds is 4C, so the sum of squares is at most 2^86 f³.
At λ=2^150 the moment exponent is at most 2 and the adverse
exponent is at least 65536. The uncapping error uses up to 2N
inputs even for intersecting lines. The exceptional fraction follows
by the integer comparison
2^320(2N+1+N·2^2053) < 2^2595.

At a half comparison fix opposite labels before restricting to first
equality. The two preceding laws can share tables. The two differing
nonce words remain independent under the fixing, and the current
table is independent of the preceding maps for each fixed test.
Equal input pairs have already been charged at the differing quarter.
This justifies using the off-diagonal bound only for distinct inputs.
Enumerating ranks a²+t by the two cases of the note gives half counts
(25,25), (17,17), (15,15) and quarter counts (5,5,5,5), (5,4,5,4),
(4,4,4,4). The sums of binomial counts are 640,304,234. Multiplying
by 8 and the respective owner counts gives 81920,77824,119808.

## InteriorHistory2752 §7 — verified

Write composition as ordinary function composition. For canonical a,
sort a=a by applying permutation invariance to any preimage of a.
The proposed map sends σ to (x,τ) with x=a∘σ and τ=σ∘p(x).
Then a∘τ=a. In fact for **any** x in the fibre and any stabilizer
τ, σ=τ∘p(x)⁻¹ has a∘σ=x, since a=x∘p(x). Thus the injection
is a bijection, and m!=|F(a)| M(a). This also handles m=0 and an
empty date alphabet. I checked inversion and cardinality over three
dates through m=6, reversing tied indices in the sorting permutation,
for 23116 input pairs (a,σ).

For Arrival.law_bound use order x=p(x), so the sorted rank price
is exactly bill. The singled-out coordinate x 0 has sorted index
(order x).symm 0 as in Arrival.first. Summing the run choices before
using the fibre identity avoids counting permutations of equal dates
as new histories. A compulsory token stays outside the permutation.

For carry, fix x first. Injectivity on this fibre gives the same sum
on its image, and nonnegative v permits enlargement to T(x). Multiply
the uniform suffix bound by nonnegative w(x) and sum. At the empty
suffix V=1 suffices. With fixed initial tokens, carrying their order
and the date/list positions reconstructs each surviving token. No
survivor permutation factor is needed. In HistoryFiber.fiber_payment
apply the local product bound to the single preimage of a feasible
tuple and nonnegativity to an empty fibre. The injection concerns
already grouped histories, not individual tickets within a portion.
