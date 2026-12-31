# Capping the quota telescope at the third increment

In Uniform2754.ChainDetailed.Product at 9d3caf2bf193831e601d94e6fdfa92e02305ae5e
retain the full interface below. The width k does not need a case split.
The useful index is m, the number of late multiple groups.

```lean
theorem quotaTel (f : ℕ → ℚ) (m : ℕ) :
    f 0 + (if 1 ≤ m then f 1 - f 0 else 0) +
      (if 2 ≤ m then f 2 - f 1 else 0) +
      (if 3 ≤ m then f 3 - f 2 else 0) = f (min m 3)

theorem record_quota_fee_le (k : Fin 3) {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (z : Reentry.Core k) {K : Finset (Fin q)} (hK1 : 1 ≤ K.card)
    (R : Fin 11 → Fin q → Reentry.Run)
    {θ₀ z₀ : ℚ} (hθ₀ : 0 ≤ θ₀) (hz₀ : 0 ≤ z₀) :
    (∑ a ∈ Fintype.piFinset (recSet k z K R 11),
      (Reentry.guardLaw (Fin q)).ev (fun col =>
        Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
          (z₀ * (Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k z) col))) ≤
    ((∏ h : Fin q, Reentry.rootMass (Event.width k) K h) *
      recTotalPrice k K R * ((39 : ℚ) / 40) ^ quietSlotCount K R) *
    ∑ v : Fin 4,
      analyticQuotaU (Event.width k) q (seenAtThree K R) v *
        (((rhoNN ^ witnessNPend (recordWitness k z K R) : ℚ≥0) : ℚ) /
          (witnessDen k (recordWitness k z K R) : ℚ) *
          ∑ a' ∈ witnessSupport k (recordWitness k z K R),
            (Reentry.guardLaw (Fin q)).ev (fun col =>
              Moment.fee ((2 : ℚ) ^ v.val * θ₀)
                (z₀ * (Reentry.guardData (Reentry.routeOf k ∘ a')).g
                  (Reentry.coreWord k z) col)))
```

For m equal to zero, one or two the included prefix of differences
cancels to the indexed value. For m at least three all differences
are present and the sum is f 3. In the application f i is the mean
fee at quota chiQuota q (tauIdx q s i), for fixed sites.

For each record assignment take m = lateMultiGroupCount k K R a.
By tau4_le_of_record the observed tau is at most both q/2 and
max 1 (s/2) + m. Thus tau ≤ tauIdx q s (min m 3). Below three use
the two bounds together, and from three onward use only q/2.
The definition of tauIdx uses an equality test against 3, so passing
m directly would fail to select the saturated branch when m exceeds 3.
Antitonicity of chiQuota and of the fee in its nonnegative first
argument now bounds the observed fee by f (min m 3).

Define D i by taking the mean of the pointwise difference at i+1 and i.
Distribute multiplication and summation over subtraction to identify
it with the corresponding difference of means. This same identity
applies after summing over witnessSupport and multiplying by normW.
Keep guardFeeDiff_flat on the pointwise formulation before using this
linearity, since flatness of arbitrary differences is not assumed.
Apply record_tail_bound at thresholds 0 through 3. The coefficient of
the ith normalized fee is T i minus T (i+1) by expansion, with T 0 = 1
and T 4 = 0. The existing nonnegative tail differences, dyadic secant
and quotaStepWt_sum_eq then give the stated mixture without changing
any quota or fee.
