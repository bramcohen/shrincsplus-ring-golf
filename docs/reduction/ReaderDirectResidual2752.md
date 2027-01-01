# The direct allowance needs no second marker projection

On e865aa370 the surviving population route takes abstract Kc, hI_pop
and hKb. The older assembled theorem specializing these to kcOf is
absent. On the direct nonce route take Kc equal to ReaderAllowance.count.
In the context of Uniform2752NonceReaderInputs and its variable order,
the exact specialization for H = 2^128 is

```lean
theorem allowanceResidual (h : Inputs live star mid I)
    (L : Ω → Half → Half → Prop) (ε : ℚ) (N : ℕ)
    (mass : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω)
    (hl : (∑ o, ∑ i, ∑ j, ind (L o i j)) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) *
        (6 * (N : ℚ) * Short2755.Windows.floorQ^2)) :
    (∑ o, ∑ i, ∑ j, ind (residualR (I o i j) (L o i j))) ≤
      Short2755.Windows.floorQ * (∑ o, ∑ i, ∑ j, star o i j) +
      119808 * Short2755.Windows.floorQ * (∑ o, ∑ i, ∑ j, mid o i j) +
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * launchDelta ε +
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) *
        (6 * (N : ℚ) * Short2755.Windows.floorQ^2)
```

Apply residual_pop at that Kc with mass, h.1, h.2 and hl. Rewrite
Nat.cast_pow and Nat.cast_ofNat at the three occurrences of the half
cardinality if required. ReaderAllowance.inputs obtains h from the
two population sums. Its row calculation expands the auxiliary count
to the allowed right side, so no pointwise statement about the
original deleted-tuple projection is used. This is a specialization
for audit only. The existing grid path already applies residual_pop
generically. Do not introduce a dependency on Nonce into Reader.

Move the following intact blocks to an optional ReaderMarkerAlternative2752
importing ReaderPopSuppliers2752 and preserving both section contexts.

* In ReaderResidual2752 move kcOf through hKb_of_markers and the separate
  hI_of_vp_fibers with its threshold option. Keep the threshold on
  residual_pop, all linked time arguments, card bounds and middle count.
* In ReaderPopSuppliers2752 move hI_pop_of_dest_fibers and its local
  option. Keep the placed exchange and hL_pop_of_preExchange.
* Move corresponding axiom queries, adding any missing ones. Check the
  optional module and both ReaderPopulation2752 and Uniform2752ReaderAccountPath.

The two original files total 40975 raw B. The moved blocks are about
13500 raw B before query changes. ReaderResidual was already repriced
at 32440 in OnePath, while ReaderPopSuppliers has 5366 planned B.
Use 37806 minus the two retained sizes as the incremental delta.
Keep both optional suppliers available to independent callers. No gain
on a route that still imports them. No μG or time change.
