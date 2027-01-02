# Evaluated width transfer for the late projected certificate

The [projected size experiment](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296929251) reports that width 16 dominates both point prices for dates 8 through 40 at distances 2049, 1024 and 1023. The transfer below uses that comparison as a hypothesis. It gives the local upper bound from the width-16 checked plan for each actual endpoint, with the same row tariff and continuation grid used to check that plan.

## Comparison at the evaluation point

Let $r^+$ be $r$ with width 16. Keep endpoint lanes and last date, tariff $A$, continuation $D$, date $t$, center $k$, pending bit $p$, depth $d$, and seen bit $f$ fixed. Assume $A.Good$ and $D.Good$. Write $B$ for the corresponding `Stage` on $r$, and $B^+$ for that on $r^+$. The local hypothesis requires
$$
  \operatorname{pt}(r,j,m,a) \le \operatorname{pt}(r^+,j,m,a)
  \qquad (a\in\{\mathrm{true},\mathrm{false}\})
$$
at $(j,m)=(t,2049),(t,1024),(t+1,1024),(t+1,1023)$ whenever $t<r.last$. At the last date the idle term is independent of width, so this hypothesis can be dropped there.

For each needed price pair, `rates` has the same branches and age gate in both stages because `Row.start` depends only on `last`. Before the start, the fields are the first point price and the gated second price divided by $D.L>0$. From the start onward the fields are the maximum of $A.U$ times the first price and the gated second price, and $A.U$ times the second price. Both fields are nonnegative and increase weakly under the replacement, using `pt_nn`, $A.U\ge1$, and monotonicity of maximum.

For $x\le y$, `Rates.expand` expresses the total as
$$
  \mathrm{plain}\,(y-x)+\mathrm{old}\,x.
$$
The two weights are nonnegative, so the total is nonnegative and weakly increases. Apply `Rates.eval_line` to each single term and `Rates.eval_cross` to the product. The product increases by nonnegativity of the two evaluated factors. The assertion concerns evaluation at a common $x\le y$. A signed slope depends on the difference between the two rates, so it need not increase.

The remaining data in `Stage.extra` are common to the stages. In particular `phi` uses the common start, and the `child` calls use the same `setNow`, `updateFee`, `ticket`, `slot`, last-date test, and grid entries. Thus `near`, `far`, and `pair` agree, and their nonnegativity follows from `Stage.Good`. The pair gate $i=k$ also agrees. Consequently the evaluated extra terms are ordered. In `Stage.mode`, the idle term and `nextCount`, `mult`, and `weight` agree. Use `Quad.eval_add` and `Quad.eval_scale` and the common nonnegative weight. In `Stage.survivor`, the list of modes and the last-date gate agree. Then `Quad.eval_sum` and the nonnegative binomial multipliers give
$$
  (B.\mathrm{full}\,y).\mathrm{eval}\,x
     \le (B^+.\mathrm{full}\,y).\mathrm{eval}\,x
     \qquad (x\le y).
$$
The proof applies to all center counts, including counts above five.

## Apply the checked plan after comparison

Use the hypotheses of `Plan.Pass.local_load` with the pass at $r^+$, the actual `Valid (atLoad r n) t u`, and $n\le r.lanes$. Let $s=u.reset\,r\,t$, $B=\operatorname{stage}(A,r,t,D,s,d)$, $y=B.slots=B^+.slots$, and $x=\min(\operatorname{inactive}(r,t,s),y)$. The seen flag in the two stages agrees since `slot` only uses the last date. Use the existing `full_sum` argument in `stage_pay_load` on the actual row to bound the transition sum by `common A r t D s` times the evaluated polynomial for $B$. Multiply the evaluated comparison by this common nonnegative factor.

Obtain `Eligible` from the actual `Valid` and `Run` using `Plan.eligible`. Transfer it to $r^+$, since the row-dependent test reads the same start. As in `Pass.local_load`, reset preserves center, pending and seen. With $v=P.cell\,(\min k\,5)\,p\,d\,f$ and the matching $i=P.vertex\,(\min k\,5)\,p\,d\,f$, the surrogate pass supplies `B⁺.Checked v P.step i` and `B⁺.Tail P.shift P.ratio`. It also supplies the cell and step nonnegativity. Unfold `common` and `stamp` to expose the factor $D.L^z$, where $z=\operatorname{inactive}(r,t,s)$. With the remaining nonnegative prefactor fixed, `Stage.Tail.pay` at $z$ bounds the surrogate by the usual `common A r t E s` times $P.ratio^{k-5} v$, where $E=P.grid\,A\,r\,t\,D$.

Finally $P.grid\,A\,r\,t\,D=P.grid\,A\,r^+\,t\,D$ since `crossing` reads the same start and $A.U$. Use `Pass.good` at $r^+$ for this common grid and the existing `reset_pay` on the actual row. The conclusion is exactly the inequality in `Pass.local_load` on $r$, with a surrogate pass as its premise. Validity and the physical transition sum were used only for the actual row. The vertex and the reserved quadratic check were used only on the surrogate.

## Use in a shared suffix

At each endpoint, start with `Grid.endGrid` and apply the same suffix recipe and tariff on $r$ and $r^+$. The equality for `Plan.grid` gives common continuation grids by backward induction. For $8\le t\le r.last\le40$, the needed price dates lie in the reported comparison range, since the last date has no extra term. Keep the actual-width local checks before date 8. The date-7 check can use the common date-8 continuation.

A shared recipe still needs a checked pass for the surrogate at the relevant endpoint and tariff with its actual continuation. Sharing recipe bytes across groups does not by itself identify passes at different loads, last dates, tariffs, or continuations. The final initial-price receipt remains the one for the actual row. This argument supplies the local transfer conditional on the point-price comparisons and those receipts. It does not certify the generated plans or measure their package size.

## Independent point-price replay

At bundle revision `02c6f0d58`, the 50 endpoint declarations have widths 16, 32 and 64, with counts 25, 17 and 8. Replaying the natural-number expression in `Exact.point` using integer division, ceiling, and maximum checked both flags for all 99 date/distance pairs at each width. All comparisons held. Each of widths 32 and 64 tied width 16 in 86 of its 198 flag-specific comparisons. The rational `pt` uses the same positive divisor on each side. The transcribed proof can check the finite point inequalities directly. The replay provides an independent arithmetic check.
