# Closure check audit

ClosureChecks at cd0c3acf1 passes as a paper implication for the
statements at 9b5586cc3 and 1430b5574. The integrated run is open.

## Order of summation

In the earlier ScalarV2.checkRowStep, cMat is indexed first by w,
then m. The outer lambda of maxOverW fixes w before totalN is
called with N+1. Its summand uses the same row cw at every m,
and yMat at row m, column z. All getD calls are in range since
w,m ≤ N and z ≤ q. Thus the coefficient is exactly

    pMax z = max_{w ≤ N} ∑_{m ≤ N} W(m,w) Y(m,z).

Here Y(m,z) denotes yInt. Expanding selWeightInt, exactly one
indicator survives for each admissible pair i,j, since
i+j ≤ w+(N−w) = N. The new selectorBill at fixed w therefore
uses this same sum before maximization, multiplied by nextT z
and summed over z. Each nextT z is natural, giving the claimed
inequality pointwise and then in total. At N = 0 maxOverW
reduces to evaluation at 0.

For a diagnostic take N = 1, p = d = 1. The two selector rows
in increasing m are (111,111) and (100,400). With Y equal to
the two-by-two identity and unit continuation the former sum
of maxima is 511 and the new maximum of sums is 500. Conversely
with one column of two ones the actual former coefficient is
500, while moving the maximum inside the m sum would give 511.
These are synthetic arrays used to distinguish operations.
No equality of tests on arbitrary inputs follows.

For the consumer use List.all_eq_true at the desired k and w.
The multiplier in selected_exactRad_le is positive by denom_rate
and yCommonDen_pos. Cancellation leaves 111^w/100^w since
(N−w)+w = N. The remaining divisor is 2^244. Joining adjacent
half-open ranges covers each row once without changing valT.
This is sufficient without reversing the comparison.

## Remaining interfaces

I independently compared the theorem text through the first proof
assignment, collapsing whitespace, across the five ScalarCells files
and the forty ProductScalar cut files plus ScalarV2. The 200 headers
in the five full families, 37 scalarRootBound and selected_exactRad_le
all match. The two generic fullRadius_of_cellScalar and
scalarRootBound_of_cellScalar also match. This is a statement check.

AssemblyV.quotes_empty reduces all three negative branches at the
same D. Proof irrelevance permits the two nonmembership proofs to
differ. The diagonal term alone omits repairRate. The conclusion
does not transfer positive-branch rates. RankSlicesAll supplies the
Fact at sharedEBank. SecurityClose.images2752_security consumes four
arguments and SecurityBands.images2752_security_of_bills consumes
three, inserting KeygenFloor.hkg itself. Their applications of
Narrow.security_images2752_rankStep agree after this insertion.
No claim of equality of their separate low-bill helper thresholds
is needed. Checking the final application requires the fixed image,
closed suppliers, their dependency axioms and the same deployment
manifest for the build, replay and resource gates.
