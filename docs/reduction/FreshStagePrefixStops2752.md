# First-hit stage times on a replayed prefix (RL-02)

The four hstop fields of StageTraceCyl in
SignLogCapMomentCylinder2752 at ba5397738 transport a cut time from
equality of runAt at one endpoint. post_setup_subcylinders uses the
same condition for tEntry. A first-hit rule does not automatically
meet that condition. Execution retains exit, state, cycles and
compressions. It need not retain the intermediate state sequence.

Consider runs whose first step reads a Boolean with the same charge
in either branch. The states after that step are A for false and H
for true. In the second step both move to H with the same charge.
Both remain open. The first hit of H is step two on false and step
one on true, while the full endpoint records at step two agree.
This tests the implication from a final record without asserting
that the installed signer has these two runs.

Require equality of runAt at every n through the reference cut.
This premise is available inside fiber_is_cylinder_2,
fiber_is_cylinder_1 and fiber_is_cylinder_0. Each already constructs
hrun_read for all n through the highest stage time. Pass its first
component for each cut, weakening the bound by the existing
stage order. In post_setup_subcylinders apply
runAt_and_readBefore_eq_of_agree at each n ≤ tEntry g₁ using the
reply agreement already supplied through tEntry g₁.

For predicates P and Q on times, let p witness existence of a P
time. Suppose P n ↔ Q n for all n ≤ Nat.find p. At Nat.find p,
Q holds, giving a witness q. Minimality of Nat.find q gives
Nat.find q ≤ Nat.find p. If Nat.find q were smaller, agreement
there would give P there, contradicting minimality of Nat.find p.
Thus Nat.find q = Nat.find p.

For a stage, include the fixed time bound and the already matched
previous stage time in the test. Compare the test at each time
through the reference hit using prefix replay. On failure collapse
later cuts to the last reached boundary and prove the failure test
is determined there. The actual stage PCs, flags and live tests
still need to be tied to the installed trace. Earlier
StagePrefixWitness2752 concerns inclusion of the scan read.
That inclusion remains an independent hypothesis.
