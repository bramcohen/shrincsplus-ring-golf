# Independent review of the Step E history sum

I checked [InteriorHistory](InteriorHistory2752.md) against the matching,
label and physical program interfaces at 8f7215455. The comparison works
conditional on the stated geometry, site, word-law, selection, first-payment
and scale certificates. The following are details of the check, including
where zero extensions and the two kinds of arrivals enter. This review
does not certify the individual numerical grid entries in Lean.

## Counting into Assignment.amount

Fix the external data of §1, including exact masks, ordered list positions
and the exits of the initially labelled and newly introduced tokens.
First index genuine descriptions using the actual first divergence on
each run. Only then drop negative tests. This order gives an upper sum
even if a relaxed draw fits several run histories. The vector factor
can be pulled out since renaming labels is injective within each block
and different blocks use independent words. Retain the common target
word within a block. Remove unused guard tests before extracting the
column factor, so the helper tape for a contact at 45 pays bit 44 once.

On each label the successive endpoint probabilities multiply by counting
disjoint intervals of fair bits. Installing a run at its arrival consumes
its prescribed bits immediately. Moving the same-block post-j requests
to the end preserves the order on each label by the tie and short-range
separations of [BandCover](BandCover2752.md). This matters both for the
identity of the predecessor and for knowing the centered set at a+4.

For a transition from a root use

    T = min(T,1/B) + max(BT−1,0)/B.

Map a nonzero product term to its monomials, matching maps and vector of
labels on U. Each selected second summand puts its source in the head's
predecessor slot. The source belongs to the selected source monomial and
can be used only at its next contact. Each head has only one last record.
For a destination owned by v the source root t satisfies t+10 ≤ s ≤ v+9,
so t<v. Guard destinations have no owner and no outgoing use. These
give the local and compatibility checks for Model.ok with empty choices
outside the chosen roots. The selected summands are recovered as the
matched heads. Their factors are exactly Model.edge in Model.excess,
leaving chain factor one there on genuine extensions.

The vector recovers the ordered requests, including repetitions by
position, using FirstLists.coeff_eq and Encoding.injective. Keep distinct
large sets separate. For ordinary monomials merged by site set, upper
bound each by the same relaxed sum before adding coefficients if its
original witness tests differ. Y contains exactly the extra and guard
positions. This gives the upper sum into Assignment.amount with one
first payment for the whole sum.

## Prefix estimates

Live means extendible with the specified matching. Set the next weight
to zero on every failed extension. At a head at most the predecessor's
label survives. At any index with all extensions dead the singleton
alternative of StepBound works with any label since q>0. For empty U
the chain is the empty product, so a configuration without realizations
may still contribute one times its coefficient to the upper sum.

For a live nonhead the excluded counts are c plus the number of earlier
extras for an extra, c before j, and the ending count h after j. At first
markers use c through a+10 and at least c ∸ eₐ thereafter, adding the
earlier marker rank in both cases. Only entering labels lost by a+4
need be removed. Earlier markers avoid the same survivors. At a guard
use zero. Thus d≥q forces a dead extension.

For n=2^s and 0≤y<2049 put F(a)=floor((a+2048−y)/2049).
The count for a fresh label is

    F(un) − F((x+1)n) + F(xn) ≤ ceil(un/2049) − floor(n/2049).

The denominator is (u−1)n. I checked this by iterating s=7−k,…,45,
x=0,…,u−1 and y=0,…,2048 for u=16·2^k, k=0,1,2, giving
1,278,576 + 2,622,720 + 5,376,576 = 9,277,872 tests.
Labels.Fresh.live_step already supplies the live estimate. For u=16,
q=4, s=6 the basic price is zero, so applying L≥q before proving
support would fail.

For released records at lag at least eleven, ceil(2^lag/2049) ≤
2^lag/B. Thus the capped base for every nonfresh label is at most
one. The ordinary exit excess counts exits at turn s−11, including
the extra two only for width 16 and dates 11 through 14. Guard excesses
of three and one come from the same block and together cost at most
3e. The separate exit contributes at offset z+12 for lag ten. These
are simultaneous bounds across labels since the prefix fixes the exits.
Consequently Labels.Scaled gives the nonhead charge by

    (q−d)L/q + E ≤ L−d+E.

Division by B and Assignment.compare give the required bound by M.total.

## Applying Model.staged

Zero δ into unsupported destinations and those with d≥q. Do not delete
outgoing edges. The occurrence indices, ok configurations, heads and U
are unchanged. Hyp.sel and Discount do not inspect δ, so the original
discount step gives the hypothesis at H', Q. At j use donor one and
the full sum at both prices, with j omitted from the ordinary transport.
For the earlier roots the layout uses D and O only.

At dead destinations set b and direct to zero. Both budget left sides
then vanish. Else use b=L−d+E and restrict direct to Frame.quote at
offsets 10 through 19. Natural subtraction in rho does not enforce the
lower cutoff. For the transport over A∪D take the fast_transport part
of Fanout.physical_bill and retain the numerical directFee in site_bill.
This pays quote in direct and exitUnit in E exactly once. Hence

    b + Σ_A Δ + direct + Σ_D Δ ≤ Q.

Here Q is the positive part of P−d for ordinary sites and extras and P
otherwise. On markers first_price with the center deduction and rank
gives b + Σ_A Δ ≤ max(r−rank,0), as required by of_ranked.

For Frame.Payment split on the residual set K. If K contains a
suppressed destination or one outside the window, each product using
all of K has a zero edge. Indeed a first source has date at most j+9,
a positive excess has lag at most ten, and the lower offset follows
from the ordinary frame or 44−j≥17 for guards. Otherwise the original
grid or triple payment applies unchanged, including K empty. This
permits Model.staged with A on the left and D on the right, retaining
the residual nonheads for later donations.

## Arrival factors and final bill

The near witness remains a first marker and is absent from Y. Its
tested helper bit costs 1/2 once in either all-false branch. The near
weights sum to one since the first true alternatives weigh 2^(−i−1)
for i=0,…,z and the two residual alternatives weigh 2^(−z−2) each.
Use exact_mix with its denominator 128.

For m extras, stable sorting strings by date with exit choices attached
gives m!/∏ m_s! interleavings of indexed lists. Thus division by m!
recovers the dated list factors, including ties. Without a compulsory
arrival and m>0, Arrival.law_bound keeps the first unsorted coordinate
at the undeducted price and bounds the remaining ranks 1,…,m−1 by
their net maxima. With the compulsory word already charged,
Arrival.compulsory uses net ranks 0,…,m−1 for extras. The divisor is
(2B)^m m!, equal to one at m=0. The forced day's polynomial appears
once outside the m-th power of the sum over extra days. The exit count
is entering plus extras plus compulsory minus survivors. Keep the tail
cap joint across both side masks and sum scaled contributions when
entering counts share a compressed address.

There are 13·8·29·2=6,032 states. Off terminal support redirect the
address to (0,0,0) with zero guard charge and zero incoming weight.
This handles the universal terminal premise while link only needs
nonzero steps. Apply [Handoff](InteriorHandoff2752.md) once at the
first date and restore the scale after the path bound.

My column sums from [Joint closure](InteriorJointClosure2752.md) §4.4
for q=4,…,28, alternating pair and spill, were

    1632531462   1605252   560484232   2075920   27752549   71356

Thus pairs cost 2,220,768,243 and spill 3,752,528. The identity

    257 · 2,224,520,771 = 256 · 2,233,210,305 + 67

gives 2,233,210,306 ticks after rounding up, leaving 6,023,742
against 4,271 · 2^19 = 2,239,234,048.
