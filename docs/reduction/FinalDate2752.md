# H3 for the installed 408 last-date caps

This is the pointwise argument for finalDate of [heavy_of_retained](../../src/Uniform2752LargeRetained.lean). Use the nine degree charges of [DeepFinal](DeepFinal.md) directly. All inequalities below concern one fixed cell until the final check. The finite computations are integer or rational paper checks outside Lean.

## What changes at date 37

The installed 51 caps for this date sum to 20,972,593, exactly dateTicks 37. The eight date totals exhaust 114,961,936. Increasing four numbers in isolation would lose both equalities. Instead use the following ceilings in degree order 3 through 10, followed by the entire tail. The last column is their sum.

| width | load | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | tail | total |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|32|39|2366|196|20|2|1|1|1|1|1|2589|
|16|40|698|60|6|1|1|1|1|1|1|770|
|32|40|955|81|9|1|1|1|1|1|1|1051|
|32|41|374|33|4|1|1|1|1|1|1|417|

These are independent of the profile compression in [HighTerminal](Uniform2754WorkerThreeHighTerminal2752.md). In particular there is no inference from a saving in a different cell. The proof below uses the same method for all 408 cells.

## The physical quantity

Put n=i+1. The lower conjunct of live and the upper hypothesis give 29 ≤ n ≤ 45. Write u=16·2^k, j∈[36,44), s=40 for j<40 and 44 otherwise, H=45−j, Q=2048, D=2^(s−1−j), J=Q/D, δ=[s=44]. Use W=2^20·10^6·npos(k)·Load.common(k,n)·Load.unitCap(k). To identify the replay weight, expand npos to 2^18 times the entry indexed by k in (960·312,960·100+32·312,32·100), common to pooled(k,n)/2^200 and unitCap to

    2^81·39·135·255^15·floor(2^62/255^6)·4002 / 2^129
        times (745,820,828)[k] / (29·zm),
    zm = 2^18·z1·z3 − 36·614407 − 512·36·82 − 512·z1·6·2,
    z1 = 5·960+6·32,  z3 = 5·312+6·100.

Thus Early.weights already includes the unit cap. Use W_nonneg throughout. Swap the two finite averages in prob and pull the unit cap inside. Apply PhysicalClasses.partition at j≥34 to occurrenceCost, obtaining the nine complete pieces with outside factor W/unitCap (equivalently use the product of the other factors throughout). There is no low-count filter here.

For each target x and exact history region E write v for its representative, p for the probability of E, c for the center count and π=(a,h,z) for the packed exact snapshot. The disjoint windows give a=c plus the count of releases strictly after (4 floor(j/4) − window length), where the length is 12 for residues 0,1 and 8 otherwise. In particular c≤a≤n. Packing gives h≤3, z≤1 and h+z≤a. Put R(v) equal to the product of the snapshot reserve fees. Denote by M(c,π) the average over x of the sum of pR(v) on this exact fiber. This is regionWeight summed before any ticket or unit multiplier. Use zero prices off the displayed grid. The grid here consists of 0≤c≤a≤n, 0≤h≤3, 0≤z≤1 and h+z≤a.

At stop 40 apply outerDraw and Carrier40.regionBound to each label 3…10, then Cohort40.reindex with innerNN and folded. At stop 44 first sum all nine pieces, then apply LastFour.closeOuter, guardAt and Cohort44.bySize. These transformations give the history average of the corresponding inventory baskets times W, over degrees 3…10 and 3…n respectively. The remaining stop-40 class is handled separately below. At stop 44 only the sum is compared with the physical event. No degreewise identification of its classes is required.

## Joint mass with a certified loss allowance

Here are the intermediate inequalities needed for this application of [DeepJointCensus](DeepJointCensus.md). Fix c,π. In the offer for π multiply the fee by the indicator that the decoded pattern has center cardinality c. Keep all route tests. The resulting tariff q is nonnegative and is either zero or the original tariff by linearity of pay and price in the fee.

1. Apply bucketSum on exactly the filtered regions. For fixed target and helper bucket use traceBound on the members containing that bucket. Equal patterns among them imply equality by region_eq. For each such member builtFrom and represents give a generated representative and the required history. Its label is π by regionLabel_pat. The trace from offer_covers has the same center set by patOf_C_eq, so this trace keeps its full fee. Sum the nonnegative charges, then apply traceAverage and trace_on_tickets. This bounds M by the averaged sum of q over all traces, without assuming coverage of the discarded regions.
2. On the final layer let f be compatible with π times the indicator min(n,state.center)=c. For any coherent final frame use Frame.finish. A zero charge is immediate. At a positive completion the restriction did nothing, the decoded center count is c, and validFrame gives localFacts for that completion. Core.center and decoded_C identify the state count with this same cardinality. Rewrite the factor by paid and use terminal_price for the original positive tariff (j≥12). This bounds the frame charge by its allowance for f.
3. Put F(j+1)=f, and work backwards with F(t)=step rankPrice row t (F(t+1)). All these functions are nonnegative. Positivity of q implies original legality by tariff_pos. Thus frame_step supplies coherent children covering positive completions. Frame.cover, the induction hypothesis on each child and the allowance inequality evaluated at F(t+1) give the parent bound. Apply initial_coherent, first_node, box_root and root_bound. The result is at most value(F(0),initial)/2^256. Sum step_bound at each layer using value_edges and collection. This gives

       2^256 M(c,π) ≤ N(c,π),

   where N is the full integer layer paired with f. This argument carries the center test through the terminal comparison, which a marginal bound on π would lose.

For clarity the pruning estimate below uses the [Prefix fold](Uniform2754WorkerThreePrefixFold.md) state and edge formulas §§2–4. Use the same initial layer. For each center count m from 0 to n take count m, empty masks, group, flags and pending zero and weight ceil(2^256·binom(n,m)·(u−1)^(n−m)/u^n). For the reduced computation at each t=0…j discard entries of weight below 2^cut before reset. Let ω=1+4·pending and let D_t be discarded mass weighted by ω. Write Z_t for an upper bound on the weighted difference before discard, initially zero. Collection adds entries and integer edges have form ceil(αv) with fixed α≥0 at each source key. Thus full weights dominate reduced ones, including at absent keys interpreted as zero.

Use r(t,d)=point(u,t,d,false)/2^48. For t<j put

    g_t = 1 + n(r(t,2049)+3r(t,1024)/2)
            + 5n(n−1)r(t+1,1024)r(t+1,1023).

At j take g_j=1. To bound unrounded weighted output, fix a thinning and a mode. Ignore closing discounts, each at most one. Idle contributes at most one. Skip and join together use the near numerator twice at half rate, skip and leave the far numerator at half and at most full rate. Sum over at most n slots. Pair moves select two distinct ordered slots and alone give pending children, hence the last term. Thinning a set of l explicit and k′−l anonymous centers gives total multiplier 2^l·2^(k′−l)/2^k′=1 before restrictions. Mode totals are 4/4 for a plain source and at most 18/4 for a pending source, both bounded by ω. At j only idle is possible. This proves total outgoing weighted coefficient at most ωg_t.

There are at most (n+1)^2·2·16·8·binom(23,9) source keys. In addition to the two counts, pending bit, flags and group index, each previous block position gives at most three masks. Closing clears the lists, so there are at most nine masks using three bits. Active or retired status gives 14 nonzero types. Sorting each list gives the stated multiset count. Per key use at most 2^9 subsets, n+1 anonymous counts, three modes and 1+2·3+2·2=11 moves. Multiply the source bound by these factors and by five for child weight to obtain C. Since ceil(αv)−ceil(αw) ≤ α(v−w)+1 for v≥w, take

    Z_(t+1) = 0 if Z_t+D_t=0, otherwise ceil(g_t(Z_t+D_t))+C.

In the zero case the layers agree after discard. In the other case the coefficient bound pays the linear difference and C pays every rounding error. This proves the recurrence inductively through the final edge.

Put E₀=Z_(j+1) and let Y be the reduced joint terminal census. Each missing unit goes to just one clipped center count. In compatible the recent count is fixed. At a block boundary high is fixed and mid has at most two choices. Otherwise mid is zero and the high interval has endpoints differing by at most one even after clipping. Thus Σ(N−Y)≤2E₀ on the grid. It follows for every 0≤K≤K* that

    2^256 Σ M K ≤ Σ Y K + 2E₀ K* .                                  (1)

Indeed subtract Σ Y K after using the full bound, and dominate each nonnegative difference by its mass times K*. One may apply (1) separately to several prices when each application pays its own loss.

## Prices on the grid

Let e_d be the coefficient of X^d in

    (1+8X)^h (1+4X)^z (1+2X)^(a−h−z) (1+X)^(n−a).

For the three kinds of lane put

    U = (Q+δ+Y+Z)^(n−a) (Q+4δ+4Y+16Z)^(a−c)
        (Q−(1−δ)J+JY)^c.

Here Y inside a polynomial is an indeterminate. For fixed d the inventory coefficients in Y,Z are bounded by those of R(v)e_d U/Q^(n+d). To prove this, expand Fold.evaluate one entry at a time into selected X, away, joins Y and away·fresh Z. Divide each factor by its own reserve and put the product outside. Snapshot.rates and Reserve.fits give one permutation bounding the selected coefficients by the displayed elementary rates over Q. For the other terms drop division by the reserve since it is at least one.

For a released lane readiness requires 2049 < (1+offset)·2^lag with absolute offset at most four. Thus lag is at least nine when ready, giving join rate at most 4/Q. For old lanes lag is at least eleven and unused lanes have birth zero, giving 1/Q. The guard numerator is at most 16 and equals one for old lanes, whose birth is at most 33. The ordinary released base is at most eight and at most one for old lanes. At stop 40 the noncenter away coefficient is one and the fresh numerator is bounded by the maximum of base and guard. At stop 44 with join rate α, away is 1+α and its product with fresh cancels the divisor 1+α, leaving guard/Q. A center has join 1/D, away 1−1/D at 40 and one at 44, with zero fresh and selected. These are exactly the three upper factors of U/Q^n.

Now fix a selection set whose product is nonzero. Every selected lane is a noncenter. Reinsert the nonselected factors for just those lanes, using constant coefficient at least one after normalization. This preserves a coefficientwise upper bound even when the center constant vanishes. The remaining product is independent of the selection. Summing over sets of size d gives e_d by symmetry. This is where it matters that the permutation for the selected rates need not preserve centers.

### Terminal evaluation

Let I(u′,v′)=1020^5·merged(u′,v′) on u′+v′≤4 and zero elsewhere. At stop 44 take V=I and B=1020^5 by countPay. For stop 40 let A=2025·32400^8, B=A·1020^5. Use the following expansion of ScalarProofGuard and Rows, with the [DeepFinal table check](scripts/deep_final_tables.py).

* For ℓ remaining tests, i final centers and r remaining fresh slots form
  `P(ℓ,i,r)=Σ binom(i,u′) binom(r,v′) I(u′,v′) (r−v′)! [X^(r−v′)] ρ(X)^ℓ`
  over u′+v′≤4, v′≤r. The coefficients of ρ at degrees 0…6 are 0,1,1,3,8,27,84 and thereafter floor(4^m·280000/1048576) at m. This is the terminal polynomial after choosing the invoiced slots and distributing the remaining labelled slots. Only degrees through 46 occur. All coefficients are nonnegative so P increases weakly in i.
* With k′ initial centers and b fresh slots choose t joining slots in binom(b,t) ways. If k′+t≤8 the direct row at (i,ℓ) is the coefficient of X^i Y^ℓ in the sum over target words and test masks M of
  `32400^(8−k′−t)(a₀+b₀X)^k′(c₀+d₀X)^t(Y−1)^|M|`,
  with the four block4 numerators. The last factor expands the iterated test difference. Sum the signed terms before taking any bound. Rows identifies the resulting entries with nonnegative direct weights. At X=Y=1 only empty masks remain, with block sums 32400 and 6·32400, giving mass A·6^t. Multiply each entry by P(ℓ,i,b−t) and sum.
* For k′+t>8 use the same mass identity before clearing denominators. Since i≤k′+t and ℓ≤4 the contribution is at most A·6^t times max over ℓ≤4 of P(ℓ,k′+t,b−t). Sum both cases with the binomial multiplicity to obtain V(k′,b). This bounds every row, including the large ones.

For r=0,1 put P_r=Σ [Y^i Z^b]U · V(i+r,b). Starting at (r,0), a factor A′+B′Y+C′Z gives branches to the same index, the next first index and the next second index with those three weights. Induction on factors proves the recursion in deep_final.make. The maximal index sum is n+1≤46.

### Paths and the extra class

Let N(d,g) count full height-H interval paths of length d ending in generation g. Generate the clipped centered intervals at each generation with half width 2^(H−1−g). From previous endpoint −1 and first uncovered site 0, choose an interval containing the first uncovered site whose left endpoint exceeds the previous endpoint. Recurse at its exclusive right endpoint keeping the old first uncovered site as the preceding test position, stopping at 2^H. In the notation of deep_final_tables.paths the next call is suffix(site,right). The uncovered index strictly increases. Keeping all generations enlarges the template set while retaining its actual last generation. Write b(H,d)=Σ_g N(d,g).

For d=3…10 at stop 40 or 3…n at stop 44 let (A_d,C_d) be the sum over g of d! N(d,g) times

| case | first | second |
|---|---:|---:|
| j=39 | 0 | 2^g |
| j<39 | D−[g=0] | 2^g |
| j≥40 | D f | f·2^g |

Here f=1+[d≥11]. Dividing by D gives the off and carried prices of Carrier40 and Saturation. The carry adds one center, accounting for P₁. The factorial assigns the distinct selected owners to ordered positions. All entries are nonnegative. The resulting price per unit of M, before W, is

    K_d = e_d (A_d P₀ + C_d P₁) / (D Q^(n+d) B).                     (2)

At stop 44 the maximal lengths at j=40,41,42,43 are 17,9,5,3 by the full path recursion. Thus the replay's degree cutoff 17 in the two shifted sums drops only zeros.

At stop 40 add a single price

    K_tail = min(1,2n/2^H) Σ_(d=11)^n 2 b(H,d) d! e_d / Q^d.          (3)

Indeed H=6…9 and j+H=45. Retention is the identity, degree equals d and Population.upper applies to the realizing list itself with identity inclusion. In Moment.mixture take history coefficient p·sizeFactor(d) and population unit rates. The size factor is two here. For a fixed template the product uses distinct owners, so after the reserve comparison its sum over injections is at most R(v) d! e_d/Q^d. Use templateCount and monotone for the path bound. Apply Exterior.afterLeaf to Full.prior and Full.observed using the prior conjunct of the complete class, before averaging. This supplies the leaf factor in (3). The reserve product is already in M. This proves the separate price without using a small-load hypothesis.

## Finite inequalities and the Lean indices

For a dominating price put π*=(n,3,1). Its sorted rates dominate every allowed list coordinatewise, hence all e_d increase. At fixed c, changing old factors into recent ones increases U coefficientwise. For each r separately maximize P_r(n,n,c) over 0≤c≤n. These substitutions in (2) give K_d* and the profile substitution in (3) gives K_tail*. They require no ordering in c.

Apply (1) to each price. The physical bound is therefore at most the sum, over the appropriate degrees and optional tail, of

    W (Σ Y(c,π) K(c,π) + 2E₀ K*) / 2^256.                            (4)

At stop 44 group the upper terms by min(d,11) before rounding. At stop 40 use labels 3…10 and put (3) at label 11. In either case take a ceiling for each of the nine nonnegative rationals. In particular the missing mass in a tail charge is paid even if the same missing mass was already charged to a smaller degree.

For a direct integer check sum the three moments y e_d P₀, y e_d P₁ and y e_d over the retained records plus the extra dominating record with weight 2E₀. The first two are needed only for (2). This is exactly agg in [deep_final.row](scripts/deep_final.py). Its scale is D, keep is the first column above before f, the left shift multiplies by 2^g and the final factor restores f. The third moment gives (3). The cut is clamp to [0,256] of 240−(bitlength(num W)−bitlength(den W)+1). At these loads there is no further cutoff adjustment. The row transcript starts with j+1 weighted drops followed by the joint weights indexed as 8((n+1)c+a)+2h+z. This identifies every input to (4).

For each cell the remaining integer test is that the sum of these ceilings is at most the entry at zero-based row 3(j−36)+k and column n−29 of dates. Both indices are in bounds. The following replay from the repository root compares the actual entries, avoiding any dependence on a historical generated file or an aggregate checksum.

```sh
python3 -IB docs/reduction/scripts/deep_final_tables.py
python3 -IB - <<'PY'
import ast, re, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path("docs/reduction/scripts").resolve()))
import deep_final as f
src = Path("src/Uniform2752LargeDateCaps.lean").read_text()
caps = [ast.literal_eval(x) for x in re.findall(r'\[[0-9, ]+\]', src)
        if x.count(',') == 16]
assert len(caps) == 24
keys = [(k,n,j) for n in range(29,46) for k in range(3) for j in range(36,44)]
weights = f.large.early.weights()
ws = {(True,k,n): weights[16<<k,n] for k,n,j in keys}
specs = [f.guard.spec_for(key,ws) for key in keys]
prices = [f.make(40),f.make(44)]
with tempfile.TemporaryDirectory() as tmp:
    p = Path(tmp)/"prefix"
    f.large.fold.compile_program(p)
    rows = f.large.fold.generate(p,specs,centers=True)
    for key,spec,raw in zip(keys,specs,rows,strict=True):
        k,n,j = key
        data,loss = f.guard.decode(spec,raw)
        parts = f.row(prices[j>=40],n,j,ws[True,k,n],data,loss)
        assert len(parts) == 9 and sum(parts) == caps[3*(j-36)+k][n-29], key
print([sum(map(sum,caps[t:t+3])) for t in range(0,24,3)])
PY
```

The eight check totals in date order are 39501586, 20972593, 11118340, 8579399, 16184995, 8411261, 5758921 and 4434841. The per-cell comparison, combined with (4) and monotonicity of finite sums under rounding up, proves the required inequality with the original dateCap. The two getD defaults never fire. No change is needed to dateBounds, finalCap or the other three hypotheses of heavy_of_retained.

For transcription, separate the history comparison, the two weighted layer inductions, the positive linear terminal prices and the finite arithmetic check. A cell certificate can use integer cross products for each denominator, with ceiling b certified by numerator ≤ b·denominator and denominator positive. Replay of integer programs is evidence for the finite inequalities. The correctness of those programs and the cited physical and prefix arguments still require formal proofs for a kernel-checked result.
