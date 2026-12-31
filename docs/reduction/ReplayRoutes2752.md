# Three replay replacements after the ports

Keep all three suppliers for now. Even free proofs at unchanged
prices leave 19787278 B in the optimistic raw subtraction below.
The table is a sensitivity on the 27555974 B ranked gap in
[SizeRoutes](SizeRoutes2752.md). Zero new bytes, zero extra CPU and
unchanged consumers outside the indicated cuts are assumptions.

| Cut in the 8695-module S graph | Lost files | Raw B | B after transferred fractions | Gap after transfer |
|---|---:|---:|---:|---:|
| Profile alone | 16 | 597693 | 412226 | 27143748 |
| All WidthRun entrances including Profile | 281 | 1506756 | 1039204 | 26516770 |
| Both packed High entrances | 321 | 331112 | 228367 | 27327607 |
| Accepted to ShrinkTrimComplete2752 | 835 | 5930828 | 4090468 | 23465506 |
| Last three cuts together | 1437 | 7768696 | 5358038 | 22197936 |

Remove each set of import edges and recompute from both roots.
Profile is strictly contained in the low saving. The other three
lost sets are disjoint and their union equals the joint loss.
The Fusion row includes support files. Only 2903223 B there have
the RimArithmeticFusion prefix. The historical 327988945 B in
[RetainReach](RetainReach2752.md) precede the replacements.

Multiply raw B by (341/467)(4411/4670) from [FullScope](FullScope2752.md)
and round the total once. This assumes no competing structural
credits. To test overlap reserve 10.8.10, 11, 14, 39 and 40 in full
for the same Fusion data, intervals and row proofs. Restoring
1997969 B before applying the fractions leaves 2712477 B for
Fusion and 3980047 B combined, a gap of 23575927 B. This is a
scenario. It assumes all five discounts were taken together.
Check their actual scope, signer reach and replacement proof cost
on an integrated tree before claiming any credit.

## Decision table after checking the remaining overlaps

**Use [ResidualMix](ResidualMix2752.md) for the updated nine-row
comparison including the reduced rank books.** The earlier comparison omitted 10.8.32, worth 468165 B
from Fresh28 above S9, and 10.8.23 plus 10.8.35, worth 576000 +
222582 B on the nine ScaleAdaptiveCompact modules. All nine and
Fresh28 are in the Fusion removal set. In particular all 3480
entries of the eight active degree-28 triangles can be recovered
from degree 34 by dropping the last six entries of the matching
rows and dividing by (1020 · 32400)^6. This is the already priced
shared-grid route, not an extra saving.

The eight reserves sum to 3264716 B. This leaves 2666112 raw B
on Fusion and 4503980 on the union before transferring fractions.
The individual estimates assume a free substitute and unchanged
reach elsewhere. They are ceilings for this particular scenario.

| Route | Best identified replacement | Planned saving B | Change in candidate μG | Closed-form assessment |
|---|---|---:|---:|---|
| PairedLow with Profile | Direct charge bound or payDirect from 66 Beyond bounds | 1039204 | 0 or −11369672381/75500000 | No uniform proof located |
| PairedHighQ | Direct largeBill bound or original from Endpoints | 228367 | 0 or −4860823507/151000000 | Endpoint certification open |
| Fusion | [Integral moments](FusionMoments2752.md), 108 equalities and 51 upper bounds | 1838807 | 0 | Exact formula, direct expansion too large |
| Union | All zero-loss alternatives, round once | 3106377 | 0 | Remaining gap 24449597 B |

[The interval test](FusionIntervals2752.md) saves only 4137 bits
of arithmetic width in a hypothetical exact certificate. Keep all
three ports until a cheaper substitute has a checked consumer.

## Low and high bills

[PairedBudget](PairedBudget2752.md) proves the price conversions and
gives the consumer changes. The exact zero-loss targets are

~~~lean
Ledger2754.charge (smallBill pairedRate) ≤ (2786815191 : ℚ) / 10^6
10^6 * largeBill (during bothRate) ≤ (109 : ℚ) * 4002 / 4379
~~~

For a proposed low bound L and a proposed high bound H on these
left sides the respective changes in candidate μG are
197/151 times (L − 2786815191/10^6) and
197/151 times (4379 H/4002 − 109). Thus the requested targets
each cost zero. Rounding low to 3636 candidate μG loses more
than the generic balance permits.

* Low has a sufficient paper interface. Prove
  `∀ (k : Fin 3) (q : ℕ), 7 ≤ q → q ≤ 28 → LowRow.Upper k q (direct k.val q)`
  in PairedLowSeven. Its payDirect then gives 2671387045/10^6,
  saving 11369672381/75500000 candidate μG. This asks for 66
  bounds. The existing early proof only handles the first six q.
  A Profile-only change keeping the stages must still prove
  Verified for the supplied tables, including coversMatrix in
  ShrinkExactRows2752. A bill inequality alone provides no such data.
* High has the sufficient target
  `∀ k q, q ∈ JoinedPrices.endpoints k → Capped.Checked k q true`.
  PairedHigh.original and scaleBill then give a scaled ceiling
  84325769/10^6, saving 4860823507/151000000 candidate μG.
  This certification is stronger than the priced scalar goal.
  The current packed schedule supplies a different proof at 109.

These are conditional implications. I found no paper establishing
either missing uniform premise without replay in the sources
surveyed in PairedBudget. The stronger savings require changing
the booked amounts in the downstream balances.

## Fusion at zero loss

At d4b7c89d3 ShrinkTrimComplete2752.completed34_by_rows proves
a conjunction. ChainRimAccepted.finalPrice needs only the second
projection via ChainRimBridge.priceEq. In the open namespaces there
the sufficient target is

~~~lean
∀ c h : ℕ, c < 6 → c+h ≤ 28 →
  RimArithmetic.numerator c h =
    (Reentry.Uniform2754.HighSource.Rolling.get (lookup candidate78 c) h : ℤ)
~~~

One can instead prove finalPrice directly. Here is a closed finite
formula for that weaker test. In RimArithmeticDef.contract allow
the parameter A to be an integer, changing only the cast in A−d.
Let C(c,h) be block [9,8,7,6] at (0,0), with A = −77 and with
the original later unchanged. Write D = (1020 · 32400²)^79.
The exact target, in the ChainRim namespace with this integer block
defined as centered, is

~~~lean
∀ c h : ℕ, c < 6 → c+h ≤ 28 → (centered c h).toNat = nums c h
~~~

It is 29+28+27+26+25+24 = 159 tests. It costs zero μG.
Equality of positive parts suffices even where the signed
coefficients differ. No mixed upper theorem is needed at this edge.

### Proof of the reduction

Let E be forward shift in h. For fixed c, the h-th difference
(E−256)^h of the numerator at zero is C(c,h). Indeed tree is
linear in its callback by induction on its depth, starting with
subtraction and composing two finite signed sums. Hence slot and
runSlots are linear by addition and list induction. Work inside
one contract at fixed p,v,d. For each f,i,j the kernel and later
value are independent of the original degree r. With X=179−d,
the remaining coefficient summed over f+j ≤ r ≤ h is

    Σ choose(h,r) (−256)^(h−r) choose(r,f) choose(r−f,j) X^(r−f−j)
    = choose(h,f) choose(h−f,j) (X−256)^(h−f−j).

Choose the f and j positions first, then r−f−j from the rest.
The binomial theorem gives the equality, including the empty
remainder. This proves the shift assertion since X−256=−77−d.

Apply ChainRimBridge.scaled to the integer list of numerator values
from 0 through h. On the accessed indices its rational sequence
is exactly transfer by definition. By step and induction the list
power at index zero is the signed difference above. Thus the
positive part after inverse transformation is C(c,h).toNat / D,
using D positive, just as in priceEq. The candidate side is
nums c h / D. Cancel D. For c ≥ 6 both sides are pulse0.
This proves the reduction.

An upper bound on each original numerator cannot replace this
test. At h=1 increasing the zeroth entry from 0 to 1 while keeping
the next entry 1 changes the positive difference from 1 to 0.
All entries increased weakly, yet the resulting bound decreased.

This paper proves the identity, leaving the 159 evaluations open.
A direct expansion is expensive. Each tree at depth two has 16
signed leaves with multiplicity, and each slot adds both turns.
Four slots give 32^4 branches before merging and the later block
has another four. The formula by itself gives no practical time
bound for kernel reduction. I found the exact replay proof and
the conditional priceEq bridge, but no independent paper closing
the transformed equalities. Prioritize a shared evaluation proof
only if its measured size beats the residual after overlap.

Run [ReplayRoutes2752.py](scripts/ReplayRoutes2752.py) with python3
-I -B and the same frozen directory as PairedBudget. It checks
the import cuts, prices and all coefficient identities through
degree 28. It does not evaluate the candidate rows.
