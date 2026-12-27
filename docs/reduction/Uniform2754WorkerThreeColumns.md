# Three ordinary columns from public tables

The [36 percent theorem](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPTopPoint36StoreUAC.lean#L37-L65)
can take **33 Product cells**. Use width 16 at loads 9 through
27 and width 32 at loads 12 through 25. On the other 51 cells
use the two public integer literals and one scalar root per
cell. This includes all 44 cells formerly priced by the
aligned pages. One diagonal choice, d = 2, works throughout
the Product part.

Here are upper bounds in μG. The mean and regular columns
allow 9712 for the same repair rate. Regular includes the
reserve. Diagonal includes neither.

| Product cells | Diagonal choice | Mean | Regular | Diagonal |
|---:|---|---:|---:|---:|
| 33 | d = 2 | 37791.496725589 | 19336.191954089 | 7034.283003746 |
| 33 | Cell minimum | 37791.496725589 | 19336.191954089 | 7026.128948222 |
| 40 | d = 2 | 37701.561760195 | 19270.813893111 | 6968.099591908 |
| 40 | Cell minimum | 37701.561760195 | 19270.813893111 | 6958.141545543 |
| Limits | | 40000 | 19573 | 7046.28 |

The statements are conditional on the repair bound and on
the actual Product certificates in §3 for the chosen cells.
The arithmetic concerns the readouts of those certificates.
It does not prove the physical comparison or the remaining
hypotheses of the theorem. The
[replay](scripts/Uniform2754WorkerThreeColumns.py)
uses only public Lean sources at `3390f1af`.

## 1. Which rates to supply

Write k for tier, u = 16·2ᵏ for width and q = i+1 for load,
1 through 28. Here q always denotes the load. Write

    C = Load.unitCap k,       p = Load.commonPrice k i,
    R = repairRate k i,       s = 5713/4002,     U = 10⁶,
    W = U s p C,              M₁ = U s · tableCost repairRate.

Use [the three StoreC definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductAssemblyStoreC.lean#L21-L36)
with **A = ∅**. Supply D at every cell, using §2 outside
the chosen Product set and §3 inside it. The resulting
unweighted ordinary readouts m,f,h are `meanRoot`,
`feeRoot`, `diagRoot`. Thus the three cell prices are

    R + C m,             R + C f,             C h.                 (1)

These bound the reads of `Load.linearFee`,
`Draw2754P.trueDirectFee` and `Draw2754P.ordDiag` by
[CellDataC.bounds](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductAssemblyC.lean#L61-L82).
In particular the regular input prices the true ordinary
fee plus repair. No positive-part column enters (1).

This choice of A matters. At the conventional
[44 aligned cells](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L84-L99)
the [aligned definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductAssemblyStore.lean#L30-L40)
use `Mean.v` for the mean, `S9.v` for the fee and half
the ordinary mean for the diagonal. The published use of
the mean as a fee bound does not identify `S9.v`.
The construction below needs no equality between those
pages and no hypothesis identifying an exported mean pack.
It supplies (1) directly. It does not claim numerical
bounds for the old choice A = `alignedCells`.

## 2. A scalar cell from two literals

Let (a,d) be [literal k i](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29CostLiteral.lean#L9-L98), and put

    m = a / (2¹⁹² u^q),        f = d / (2¹⁹² u^q).

Here 0 ≤ d ≤ a on all 84 rows, checked by integer comparison.
At any such cell write T(θ) = rd k i (ordFeeAt θ).
We first prove

    T(0) ≤ C m,                T(width) ≤ C f,                    (2)

where width in an argument of T denotes `Moment.width`.
By [the fee expansion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPHfeeExpand.lean#L48-L62) T(θ)
is the expectation of the fee at θ of the random variable

    X(b) = C · ordinaryMass k b,        b uniform in Bucket q.

X is nonnegative by [the indicator average](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29ContactsOrdinary.lean#L9-L12)
and [capPos](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29HeavySum.lean#L7-L8). Thus T is
[nonincreasing for θ ≥ 0](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPDiagLemmas.lean#L45-L65), including at zero.

For (2) use [selectedPlan](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29Settled.lean#L8-L16)
and [fullTable](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29FullBundle.lean#L12-L31).
At this single k,i take the comparison inside each of
[checkedMean and checkedDirect](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29LiteralBridge.lean#L7-L25).
Apply `initialBill` at 0 and 16 with `fits`, rewrite by
`values.1` and `values.2`, divide by u^q and multiply by C.
Using [dyad](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29Point.lean#L7) at
[scale 2¹⁹²](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29IntegerBase.lean#L8) gives

    quoteFirst candidatePlan k i ≤ C m,
    quoteOwners candidatePlan k i ≤ C f.

* Apply [firstCellRate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29ContactsFirstAll.lean#L34-L46) to
  the linear fee. Its read is R + T(0) by
  [rd_first_eq](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellBoundsC.lean#L40-L51),
  [tableRead_eq and rd_add](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellBounds.lean#L37-L45)
  and [repair_read](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellBoundsB.lean#L60-L63).
* Use [trueDirectFee_le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPFromDrawsOffsetATrue.lean#L32-L67)
  on each block and [cellDirect](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29ContactsGridDirect.lean#L41-L50)
  with q ≤ 28 and the three fields of the plan, exactly as
  [in tableDirect](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29ContactsBill.lean#L42-L54).
  The read on the left is R + T(width) by
  [ordFee0_eq_at](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellBoundsB.lean#L27-L30).

Cancel R separately in the two inequalities. This proves
(2) without subtracting any repair from a diagonal.

Here is the complete [CellDataC](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductAssemblyC.lean#L19-L55)
specialization. Use a single root of weight 1 with score X.
The coin type [Bucket q](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29Batch.lean#L1-L7) is
`Fin q → Ticket` for [Ticket](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29ExactDraw.lean#L3-L10) =
[Route × Ranks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29Layout.lean#L7-L10) =
`(Fin 64 × Fin (2^46)) × Fin (255^15)`.
All three factors contain zero. Thus `((0,0),0)` is a ticket
and the constant vector at this ticket inhabits the bucket.
Its cardinal n is positive. Give each bucket weight 1/n.
The sum n·(1/n) = 1 gives [Law.unit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/RateBridge.lean#L30-L37).
The fee expansion above gives `hfeeAt` with equality for every θ.
Set the interpolation fields to a = 1, b = 0, t16 = width.
Here width > 0, so a+b = 1 and (a+2b)t16 = width as required.

Set `st` false at this root. Give it lanes

    L(r) = m   for r < 16,      L(r) = f   for r ≥ 16.

By [Th](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellBounds.lean#L52-L53) the first thresholds
are nonnegative and the rest are at least width.
Equation (2) and monotonicity prove **every** `scalarLane`
inequality, including r = 0 and 48. This branch prices
the whole distribution on buckets.

Fill the page fields independently of every Product cell.
Take the same q as the load, V = Cst = 0 and G = 0 pointwise.
Use [Offers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductReceipt.lean#L32-L34) with payment 0 and
items [] at every block and state. Thus
[stepSum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductStore.lean#L140-L145) is zero on either page.
For [Receipt and Model](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductReceipt.lean#L61-L75),
`wt` is vacuous. The tests `nz, anti, step, last, term, recur`
all reduce to 0 ≤ 0. Take the all-zero state and scale zero
for `rs,sc`. Each of `hroot,hsc,hL,rootCost` requires `st`,
which is false. Thus the 51 scalar cells need no Product
comparison. Their only lane obligations are the
`scalarLane` inequalities just proved.

For these data [Phi](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellBounds.lean#L110-L112)
at zero is f, and every positive choice e ≤ 15 in
[qCell](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellBoundsB.lean#L86-L88)
costs m/(2−2⁻ᵉ) ≥ m/2. Thus h = min(m/2,f) exactly.

## 3. The forty Product cells

Take [productCellDataCV2](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductScalarAllV2.lean#L227-L242)
for each chosen (k,i), with q = i.val+1. The
[scalar proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductScalarAllV2.lean#L214-L229)
and [hfeeAt_prod](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L599-L619)
are already arguments inside the construction. Here are
the two remaining checks.

**Guard for M.** On the 33 retained cells the premise of
[model_bank](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752QuietCellBank.lean#L23-L29) at the
[actual table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L524-L535) is

    productGuard k i = bankG (i.val+1).

It holds. Split on the two natural indices k.val,i.val.
For (0,q−1), 9 ≤ q ≤ 27, the
[guard selector](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L196-L239)
reduces on the left to `Cell<q>_16.G<q>_16`.
For (1,q−1), 12 ≤ q ≤ 25, it gives the width-32 version.
In both cases project that very conjunct of
[cell_guards_bank](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752QuietCellBankAll.lean#L51-L91).
This is equality as functions. The offers for M are the
ones at the same indices, with
[productOffersOK](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L288-L302).

For the comparison using all 40, the same proof covers 39.
At (6,16) use [model_bank_6_16](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductModelCongr.lean#L31-L44)
with k = 0, the [selected offers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L151-L155)
[Oe6_16](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell6_16V2.lean#L313-L318)
and `productOffersOK` there. This uses only
[supported equality](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell6_16Guard.lean#L108-L110)
at the terminal block, r ≤ 48. A global function equality
for that cell is unnecessary.

**Physical root cost, open.** Write Oe = productExactOffers k i.
For **each** j : Fin q with j.val < 8 and **each** natural r ≤ 48
require the following inequality from
[rootCost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductScalarAllV2.lean#L233-L242).

    fee1 (nuLawProd k q (j.val+1)) (ZProd k q) (Th (t16Of k) r)
      ≤ Load.unitCap k · (scRoot (Event.width k) q j ·
          CstPhysV2 k q Oe 0 (rsRoot j) r).

That is 33·8·49 = 12936 inequalities on the retained set.
This includes lanes beyond those read for the final prices.
Section 3.2 calculates V at the roots. The comparison with
CstPhysV2 needs a separate proof.

### 3.1 Root weights and interpolation

Read through [the table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L499-L546),
[toC](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellTableCV2.lean#L92-L123) and
[toData](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellTableC.lean#L65-L104). They keep w, L,
a, b unchanged. At t = j.val+1, 1 ≤ t ≤ q, write

    Pₜ = binom(q,t) (u−1)^(q−t) / u^q,
    Vₜ(r) = productPage k i 0 ⟨t,0,0,0,0⟩ r.

The [weight](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L1699-L1710) is u Pₜ.
Both branches of [productL](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L283-L286)
have a compensating 1/u in
[LRootGe9](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L1721-L1726). So the weighted
sum B(r) = ∑ⱼ wⱼ Lⱼ(r) is

    Σ_{1≤t≤min(q,8)} Pₜ Vₜ(r) / ((40/39)^(q−t) 2¹⁷²)
      + Σ_{9≤t≤q} Pₜ productScalar0(k,i,t) / 2²⁴⁴.                (3)

Here [rho](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductStore.lean#L55) = 40/39. There is no root
at t = 0. Keep the second sum at **all** r.

For 0 ≤ e ≤ 15 put

    Hₑ = B(16−e)                                      if u = 16,
       = (15 B(16−e) + 67 B(17−e))/82                 if u = 32.

These are precisely the [two secants](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L1684-L1697).
At width 32 the threshold at lane 16 is 82/149 times
`Moment.width`, and (15+2·67)/82 restores the width.
The three [readouts](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductAssemblyC.lean#L61-L63) are

    m = B(0),            f = H₀,
    h = min(B(0)/2, min_{0≤e≤15} Hₑ/(2−2⁻ᵉ)).                    (4)

Thus h ≤ 4 H₂/7. This one comparison per cell suffices
for the first row of the opening table.

The [published calculation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/generators/CandidateOrdinaryDiag.py#L152-L181)
takes the minimum **before** summing over t. The
[cell inequality](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellBoundsB.lean#L86-L98)
uses a single threshold for the weighted sum. A sum of
minima is a lower bound on that minimum of sums.
In μG the former gives 6857.954827195 on the 40 cells.
Using (4) increases this by 16.038875737, rounded up.
The exact minimizing choices in (4) have counts

| u | e = 1 | e = 2 | e = 3 |
|---:|---:|---:|---:|
| 16 | 6 | 11 | 5 |
| 32 | 5 | 13 | 0 |

No interchange of a minimum with an expectation is used.

### 3.2 Reading V from the public definitions

The script starts at the roots in (3). Here is why the
integer recursion reads those entries. It works with Lean's
packed 144-bit fields, using Python integers throughout.

1. The [page selector](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L107-L149)
   and [scalar selector](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellsAll.lean#L242-L281)
   choose the corresponding `Cell<q>_<u>Defs` entries.
   For instance see the [radii and quota](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell27_16Defs.lean#L2489-L2596),
   [scalars](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell27_16Defs.lean#L2597-L2619) and
   [twelve banks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell27_16Defs.lean#L2620-L2699)
   at (27,16). Read the radius at (j,k,m) with default
   zero, as in the defining cases. Here and below k inside
   a state is its first coordinate, distinct from the tier.
   For q ≥ 7 the radius index is (9j+k)·32+m with j ≤ 10,
   k ≤ 8, m ≤ q−k < 32. The script checks the selectors,
   bank links and split trees, including their strides.
2. A [bank build](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L57-L64)
   at depth d, base b and stride s reads f(b+s i) at
   i < 2ᵈ. Induct on d, separating the low bit of i.
   The same argument applies to
   [edges](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L153-L161) and
   [pairs](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L107-L124).
   Thus splitting off low bits into subtrees does not
   change a lookup. On supported states use
   [rank inversion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L226-L259)
   and [pageOf_eq_lane](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L961-L966).
   The contract table uses the same rank for (k,x,y,m,older)
   followed by the role and, at j = 3, the shift. The
   script checks [the active tests](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L588-L623)
   on every reached contract, including the shift mask
   in each bank definition. Hence
   [contractLeaf_eq_edgesAcc](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L796-L817)
   permits caching by those arguments. In detail the rank
   is below binom(cap+5,5) at cap = min(q,9). For caps
   7,8,9 the bounds are 792,1287,2002. Tripling them
   fits the depths 12,12,13, and multiplying by twelve
   instead fits block 3 at depths 14,15,15.
3. At j = 11 evaluate [computeGuardFee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L362-L390)
   with the listed means and three histograms. Accumulate
   [arrivals](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L392-L408) in five bins
   with the last absorbing. For n = q−k−x−y−h use counts
   h,w,n−w at rates 1920,480,240 over 79872, respectively.
   A dot product with the five upward-rounded entries
   divided by 2²⁰⁴·79872^(n+h), rounded up, gives each
   [guard lane](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L536-L545).
4. In a step use [rawOffers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L445-L516).
   The selection polynomial with the displayed (a,b)
   there is (1+2X)^w (b+aX)^(n−w) with denominator b^(n−w).
   At coefficient z of degree t, choose l of h and let
   m = t+l. The discarded terms use
   z binom(h,l) 400^l 111^(h−l) rad(j,k,m), since
   4^l 100^l = 400^l. Round their **sum** after multiplying
   by 40^n 111^(2x+2y) and dividing by
   b^(n−w) 100^(h+2x+2y) 39^n 2^(4+12j).
   Retained terms use the two roles when (t,l) = (1,0),
   the chord in older count on blocks 3 through 9 and the
   quota split at block 3. Round each role, chord and
   quota **product** up at 20 bits before adding terms.
5. Decode the [edge bank](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductEBankDefs.lean#L5401-L5415)
   by [unpackCompactEdge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L410-L443).
   Each set bit of the 21-bit mask consumes one 60-bit
   weight. The shape, role, k and m occupy radices 5,3,9,5,
   giving 675 slots in the shared bank. The (6,16) bank
   uses 4,3,7,5 for 420 slots. Bit zero uses the child's lane zero even on
   positive lanes. For bit i > 0 and quota shift v, read
   the child's padded panel shifted by i−1+v fields, as
   in [edgesAcc](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L547-L565).
   For a positive lane r this reads lane r+i−5+v clipped
   to [0,48]. Lane zero always reads zero **as an index**.
   Add the payment in every field and all weighted edge
   terms from the already determined next bank. Round up
   at 68 bits and [pad](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L518-L534)
   again, placing four copies of the mean below and
   twenty copies of lane 48 above. This is
   [buildStepBankFast](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCellCommon.lean#L630-L657).
6. There is no carry between fields. At a guard each lane
   is at most lane zero, checked directly. The preceding
   step preserves this comparison by nonnegative weights
   and common payment. At every step the script checks
   that the lane-zero accumulator plus 2⁶⁸ fits within
   2¹⁴⁴, so even the rounding addition fits separately.
   All rounded outputs fit in 76 bits. Masking after the
   right shift therefore gives the individual ceilings.

For (6,16) use the local [rank inverse](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell6_16Data.lean#L328-L339),
[direct radii](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell6_16Defs.lean#L141-L150),
[guard](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell6_16Defs.lean#L493-L521),
[edge groups](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell6_16Defs.lean#L2382-L2403),
[offers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell6_16Defs.lean#L2405-L2485) and
[uncached steps](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2752FinalPProductCell6_16Defs.lean#L2529-L2585).
The guard base there already includes division by six.
Caching a deterministic edge sum leaves this definition
unchanged. This cell is unnecessary for the 33-cell route.

Only root lanes 0 through 17 are needed in (3) and (4).
In particular no identification of the entire 49-lane
page with the Python generators is needed. The
[generator shift](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/generators/CandidateOrdinaryDiag.py#L119-L143)
can clip the quota shift before the edge shift. The Lean
step adds both shifts before clipping. At a positive
root lane at most 17, the first three edge increments
are at most 8,8,9 by the decoded masks. Thus on arrival
at block 3 the lane is at most 42. Even with the quota
shift ≤ 3 the intermediate index is at most 45. There
is no early upper clipping there. A path at lane zero
stays there. This explains why that distinction poses
no problem at the lanes used for (4).

## 4. Adding the columns

Use [tableCost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29ContactsBill.lean#L10-L16)
with [commonPrice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29Normalize.lean#L7-L24),
[the pooled banks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29Pooled.lean#L8-L14),
[unitCap](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29HeavySum.lean#L7-L8) and the
[point ratio](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Uniform2754DrawPScale.lean#L14-L29). In detail,

    Z = 2¹⁸ · 4992 · 2160,        Zm = 2826571050756,
    p = 2¹⁸ nₖ · pooled(k,q) / 2²⁰⁰,
    s C = [ Z · 2⁵² · 255¹⁵ · ⌊2⁶²/255⁶⌋ · 5713 / 2²⁵⁶ ]
          · 2¹²⁷ · aₖ / (29 Zm),
    n = (299520,105984,3200),     a = (745,820,828).

Indeed [the place counts and acceptance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Short2755.lean#L64-L76)
use [the parameters](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Short2755.lean#L15-L27) with
2⁸¹·39·135 = Z·2⁵². Use
[the load scale](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29Heavy.lean#L29-L30), the
[slot rates](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29Distinct.lean#L8-L10) and
[the reduced mass](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Windows93.lean#L9).
This accounts for s once.

Here are ceilings of ∑Wm, ∑Wf, ∑Wh. Each sum uses
unrounded rationals, with the minimum in (4).

| Cells | Ordinary mean | Ordinary fee | Diagonal |
|---|---:|---:|---:|
| 44 scalar | 186.959636272 | 113.597877545 | 84.147842612 |
| 40 Product | 27802.602123923 | 9445.010844633 | 6873.993702931 |
| Together | 27989.561760195 | 9558.608722178 | 6958.141545543 |
| 51 scalar and 33 Product | 28079.496725589 | 9623.986783155 | 7026.128948222 |

For the smaller set retain the Product cells of the opening
paragraph. In particular (6,16), (7,16), (8,16), (9,32),
(10,32), (11,32), (26,32) all use §2. To see the count is
sharp **for these two pricing choices**, start with 84
scalar cells. For each of the 40 possible replacements the
saving is W times the difference of the two diagonals. The
33 largest savings are positive and occur on the indicated
set. The best 32 leave at least 7059.979441941, rounded
down, exceeding 7046.28. This says nothing about a third
price or a different diagonal allowance.

By [additivity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/3390f1afff8a834cf55985b1b34b1698c4912c1e/src/Alias29ContactsBill.lean#L38-L40) (1) gives

    mean     = M₁ + ∑Wm,
    regular  = M₁ + ∑Wf + 10⁶ · 30980811/151000000000000,
    diagonal = ∑Wh.

Assume M₁ ≤ 9712, allowing for the
[conditional 9711.805207765](Uniform2754WorkerThreeReceiptSum.md#3-scaled-grid-and-totals)
on this same repair rate. Then the opening table proves
`hm` and `hr` for a = 19573. Use c = 7046.28/10⁶ in
`hcol` and `hc`, since 0.36·19573 = 7046.28.
The high hypothesis `hh` with dd = 1090 is separate.
At these choices a+dd = 20663 ≤ 21150 and dd ≤ 1150.
Thus the three ordinary column checks fit simultaneously.
This leaves the high and repair inputs, Product comparisons,
and the law, reader and machine obligations unchanged on the retained cells.

## 5. Replay

From the repository root with the pinned Git object available,

```sh
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeColumns.py
```

Append `--rows` for the 84 unweighted m,f,h triples,
in (q,u) order, using all 40 Product cells. The script
checks the offer and guard dispatch against the 39 guard
equalities and the supported case, then calculates the 317 bank
roots and 361 scalar roots of those 40 cells. It reaches 460999
states across the cells and 4427765 retained terms. The largest
pre-round lane-zero accumulator is 142 bits. The two SHA-256 checks use ASCII
integers or reduced fractions separated by spaces and LF
after every row, including the last.

| Data | Order and columns | SHA-256 |
|---|---|---|
| Integer roots | q u t, then Vₜ(0)…Vₜ(48) or the single scalar | `63ff21ae4af2016f66c4673948e7cd0d8f1f02fc13e117410e13ab1ba8741dbf` |
| Ordinary prices | q u m f h | `5156214cb9d03ee1bd81d2598fe22d101051c8c452e0737b18d7f15debd92f9b` |

This is a finite integer replay of the named definitions.
It does not run Lean or supply a kernel certificate of
these sums. Using A = ∅ removes the need to price any
aligned page. An existing module that imports those pages
can still require them to build.
