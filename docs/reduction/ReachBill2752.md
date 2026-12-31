# Vacuity audit of the six-block bill

At cee444f0abf4f09f2509f38dac20fcf8d441ef0a, Six.reach_bill is a
valid conditional theorem. Its price premise is impossible whenever
a priced interior row has strictly positive weight. The witness of
Reach does not restrict the independent universal counter in price_le.

At p=2, [price](../../src/Uniform2754ChainRadiusProofJointShiftLightSixTransfer.lean)
sets b=5. Then countStage reads W (7−(5+1)) = W 1. More generally
p=1 through 6 read W 0 through W 5. Only W 0 and W 6 are fixed by the
premise. Take counters equal at every index except 1. Set that row to
zero in one and to the constant natural N in the other. The dot and
[lineCost](../../src/Uniform2754ChainRadiusProofJointShiftLightSixRun.lean)
expressions are linear in this row, with nonnegative coefficients.
If the resulting scaled price at the constant one row is c>0 then
the second counter costs N c. Taking N greater than v(i,2)/(10^9 c)
contradicts price_le. For example c=1 and v(i,2)=10^9 allow N=2
as a counterexample to that abstract bound. This does not presume
these precise constants occur in a supplied ticket. The argument
requires a positive coefficient and makes no claim for a zero row.

## Corrected statement

Use the same counter in the chain and every price. The following
statement is the one supplied in Uniform2752RadiusCounter at
8cc88b350ceef0da557949184db3339003cde76c.

```lean
theorem chain_bill {q : ℕ} {Z : WideFinal.SmallLane.Panel}
    (ok : WideFinal.SmallLane.Prices q Z) (t : Fin 28) (hq : q = t.val + 1)
    (lo : 3 ≤ q) (hi : q ≤ 6)
    {V : Fin 3 → CountFee} (cert : ∀ i, TaggedOK.ReadyEnd q Z (V i))
    (W : Fin 3 → Counter) (h0 : ∀ i, W i 0 = V i)
    (chain : ∀ i, Chain (Event.width i) q [6,5,4,3,2,1] (W i))
    (H : Thresholds) (v : Fin 3 → Fin 8 → ℕ)
    (price_le : ∀ i (p : Fin 8),
      scaled t (H i t).1 (H i t).2 i (W i) (firstPrice (V i)) p.val ≤
        (v i p : ℚ) / 10^9) :
    (∑ p ∈ range 8, subtotal grid H t p) ≤ ∑ i, ∑ p, ((v i p : ℚ) / 10^9)
```

Apply TaggedOK.readyInvoice with the displayed W i, h0 and cert.
At m<6, specialize chain and split m into its six values to match
the block indices. Transport the resulting TaggedOK by hq, pair it
with price_le at this same i and apply TaggedOK.bill. The endpoint
G is redundant. If needed define it as W i 6. This is a proof
inspection, with queue validation separate.

## Consumer audit

Whole-word searches for reach_bill in Lean sources at the main
revision above and at the corrected supplier found exactly the
header comment, declaration and print-axioms command in
Uniform2754BlockFold. No application site depends on the premise.
There were also no hits in the planned hand-source snapshot.

The accepted carrier at 633220a2e13f17b934dd8ec1547d180d30a8d429
has no such use. Uniform2754CarrierBlockFold imports
Uniform2754BlockFoldGeneric and uses its Reach. In paidMixOfReach
the seed payment and accepted steps give paidFold. The top vector
dominates the actual fold by foldLeOfReach. Nonnegative entry weights
then give the comparison on that vector. No tariff reads a freely
chosen interior checkpoint. The entire Lean tree at that revision
has no occurrence of reach_bill. This finding changes no paid bill.
