# Mask after the Product sums

A second-pass alternative at ProductBatchFuse2752, 1ae4bcd6d4.
Use the same first pass, merged weights, slot order, metadata
and top bounds. Replace the four top copies by one. In particular
when all shifts are zero no masking or shifting of weighted terms
is necessary. This includes every block except j=3 by the quota
branch in Uniform2754WorkerThreeColumns.offers.

## Construction

Let R be the power-of-two radix and L ≥ 55 the second stride.
Use R = 2^144, L = 72 for the reference replay. The proof below
also allows L = 55 under either adjacent stride proposal if its
own incoming bounds hold. Let I repeat a 1 at every active slot
base R^(Li), and J be the sum of R^r over r < 48.

At each address gather split-specific H and a with 51 digits of
H bounded by a and a < 2^135. Put H + a R^53 at each slot, calling
the resulting run word B. Keep slots for all splits in the run.
Accumulate four natural numbers Z_s for s=0,1,2,3. Initialize Z_0
to pay I (J+R^53) and the others to zero. For a term with shift s
and rounded merged weight w add w B to Z_s. The lookup still uses
the original address. This groups by shift after individual ceilings
and needs no masking during accumulation.

Set M = I (R^48−1), A = I (R²−1) R^53. The result is

    Z_0 + sum for s=1,2,3 of
        ((Z_s AND A) + ((Z_s / R^s) AND M)).

Skip zero summands. In each slot check the whole quotient by R^53
plus 2^68 is below R. Read its low 48 digits and use the existing
rounding proof. Discard positions 48 through 52. No equality with
the old fused number as a whole is claimed.

## Why the quotient test is sound before the panel has been checked

Here is the local arithmetic lemma for an arbitrary slot with its
three masked contributions already combined in v.

```lean
theorem lateTop {R u p v : ℕ} (hr : 4 ≤ R) (hu : u < R^2)
    (hp : p ≤ (R+1)*(R^51-1)) (hv : v ≤ 3*R^48) :
    (p + v + u*R^53) / R^53 = u ∧ p + v + u*R^53 < R^55
```

Bound p+v by (R+4)R^51 < R^53 using R+4 < R². The division
identity follows by adding a multiple of the divisor. The same
strict bound gives a total below (u+1)R^53 ≤ R^55.

Fix a split and write u_s for the sum of w a over shift s, with
pay included once at s=0. The Fuse scalar test bounds u = sum u_s
strictly below R². Distribute the unmasked sum Z_s over slots and
write its formal contribution as P_s + u_s R^53. All 51 formal
coefficients of P_s are at most u_s, including the pay digits.
Therefore

    P_s ≤ (R²−1) sum over r<51 of R^r = (R+1)(R^51−1).

Apply lateTop with v=0 to isolate each slot and its two top digits
in Z_s. No assumption about carries inside P_s was used. Thus the
upper mask of each positive shift contributes exactly u_s R^53.
The low mask of each such shift contributes less than R^48 in each
slot, irrespective of internal carries. It accesses through digit
50, before the top and within the original slot. Apply lateTop
again with p=P_0 and v the sum of these three low results. This
proves both slot isolation and the quotient identity for the final
word **without** first assuming that any low extraction is correct.

Once u+2^68<R succeeds, each formal coefficient in every P_s is
strictly below R. The masked low digits for shift s are therefore
exactly the required entries r+s. Their sum with the unmasked
shift-zero entries at r is at most u, so there is no carry into
any neighboring digit. Unused high entries from P_0 do not change
the low 48 digits. Apply the same argument to rounding by adding
2^68−1. This proves the same checks as [Fuse](AuditBatchFuse2752.md)
with exactly the same top and panel projections.

## Replay and resource trade

Run at the repository root with the report used by ProductBatch.
The pipe carries the modified replay source, SHA256
385479bcd18aac9f3652213ec39d7e1b6c00a1c6795295bf9deadcd1b734024a.

```sh
python3 -I -B docs/reduction/scripts/BatchLateMask2752.py ProductBatch2752.py |
  python3 -I -B - "$report"
```

All 33 exact target checks pass. Report totals for 84 rows are
unchanged. Output SHA256
2150338361859e352a355d95c8e8f7d61894e2b8e3aaa785249bda3cbb50bc4a.
The reference Fuse replay masks 1678599 merged terms. Here 24423
runs have a positive-shift subtotal, with 42671 such subtotals
in total. Each uses two masks. This removes 1593257 masks,
including the masks where the original shift was zero.
The implementation also removes the two shift-adds that created
the top copies. A compiler that already specializes shift zero
needs a fresh comparison. These counts concern the 72-digit
reference runs. Recount if using paired-width sharing or longer
runs.

**G1, 0 μG, +8000 B, 0 s credited.** Reserve space for the new
projection lemmas and extra checker branches beyond Fuse. Medium
proof risk and high timing uncertainty. Under the reference counts
each net microsecond per removed mask after extra work would save
1.593257 CPU s per pass. Four live accumulators instead of one and
the upper-mask extraction can erase this advantage. Compare memory
and time including kernel replay before paying the source cost.

Supply the original ProductBatch2752.py from docs/reduction/scripts at 1ae4bcd6d. The generator checks its digest before transforming the text.
