# Concrete issue and cache inputs

Keep the direct data variable W and the readout u over directRows W
in the same dependent function. Package issued evidence, agreement,
upper rows and rank evidence in a proposition parametrized by W,
back, u and the raw/coin policy. The basis is preBasis using the
policy at PoolReadout.raw and PoolReadout.tape. The rank field uses
the direct cache built with the agreement field.

Assume W is exactly inverseOrdered a Q input d f policy. Substitute
for W before introducing u. Each field is now one of inverseIssued,
inverseAgreement, inverseUpper and inverseRankEvidence. In particular
there is no transport of an index between unrelated readouts.

For S : ConcretePopulationSpec take the instance S.memberTab and
W = S.d. Apply this function to S.back and S.readout. This gives
the inputs for the first two population inequalities on the same
installed draw as S.linkedL_pop. Equality of the direct data is an
explicit compatibility hypothesis. It must be exhibited by the
ordered source construction and is not implied by a general S.
