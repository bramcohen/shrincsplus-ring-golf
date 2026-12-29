# Combining the age and fee calculations at 2,752

Expose a single natural tariff function of d, m, r, b, s, p, y, h
and D for each q, using the [two reduced arguments](RetainFeeKey2752.md).
Use the same nested ranges, age test, and guarded payments as endCells.
With b=q-k, A=x, the cold coefficient is indexed by (p-t,D-k')
and both other coefficients by (t,k'). Multiply the cold coefficient
by the sum of the two guarded fees. The quiet term has y=t and the
hot term y=t-1. Both have h=min(q,s+p)+(q-s-b+A-t)-k'.

The reduction preserves the rounded value at every individual fee
lookup, hence it costs zero ticks in the joint budget. The two
[age maxima](RetainLanes2752.md) for hot and quiet are independent.
Their simultaneous use needs no interchange between the maximum and
the rounding operation. Substitute the three coefficient identities
and the fee identity into the nested natural sums, then use equality
of the resulting lane functions in the terminal score.

At q=6 on (k,x,y,z,tx,ty,tz)=(0,2,2,2,2,2,3), the (1,1) coefficient
of the cold maximum is 218 for d=0 and 114 for d=3. The hot and quiet
coefficients at d=0 are both 32. The integer lane functions and the
independent Python flag enumeration agreed on all four entries.
