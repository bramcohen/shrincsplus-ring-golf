# The common installed domain

Pass for 1.1.1.3 and its four children, and 1.1.1.{5,6,7}.8.3
at cd0c3acf1, using the actual definitions at 53fba08db on
bramcohen/astra-w22-nonce. This checks domain coverage only.
The retained transfer still requires Completeness.

## One domain for all the projections

Use the namespace and opens of Uniform2752NoncePoolScope,
opening Short2755.Primary.RootGame.Alias29.External.Strong2754P
for logDomain and
Uniform2752.Reuse.Mask for runDomain2752. In PopulationScope
the statement is

```lean
theorem common_domain (a : Adversary size) (Q : ℕ) :
    logDomain a = runDomain2752 a ∧
    runDomain2752 a ⊆ domain a Q ∧
    Bank.book ⊆ domain a Q ∧
    (∀ sk j, request (installationSeed sk) j ∈ domain a Q) ∧
    (∀ sk, footprint (liftM (sub.everyMessageSucceeds sk) :
      OracleComp World Bool) ⊆ domain a Q) ∧
    trialSites a Q ⊆ domain a Q ∧
    ∀ r m, msg r m ∈ domain a Q
```

The first equality is reflexive after unfolding the two domain
definitions. SignLogImage2752.sub_eq is itself reflexive at
this revision, and both domains are Bank.book union the
InstallGame.domain of the same machinePrograms and adversary.
This argument is specific to the switched image.

Use Dm = scope a (extra a Q). For the second conjunct use
scope_log a (extra a Q) after the first equality. The left
branch of the inner union gives this inclusion. The remaining
proofs in order are bank a Q, sites a Q, scope_honest a
(extra a Q), trials a Q and messages a Q. In particular the
univ.biUnion at SecretKey includes **the complete honest test**
at each key and every installation request. This is exactly
covers and sites in Uniform2752ReaderLogAssembly.retained_transfer.
No passage from one actual trace to coverage of another message
is necessary. For any q with q.1 = 0 apply bank a Q to
Bank.included. The same proof supplies all three upper rows
and the owner atom coordinates.

The distinct coverage for trial and onDraw comes from
ReaderInstalledSites2752. The first branch of trialSites
uses the footprint of sub.honest sk m for every key and
message. Apply honest_mem at the actual extension. The second
branch includes rawScope for every key, sampled coin index
and public key. Use the supplied coin witness to rewrite the
coin, apply tree_mem, then trials. This is the inclusion
in ReaderInstalledTrial2752.onDraw. It does not require
that every coin value have positive probability.

## Distinguish footprint cardinality from a run bound

The bound Dm.card ≤ 970000000 attributed to retained_transfer
in VacuityAudit16_2752 §1.3 would make even book inclusion
impossible. For example take the 2^30 distinct one-block
queries ⟨0, BitVec.ofNat 512 i⟩ with i < 2^30. They are
distinct by taking toNat and removing the modulus. Every one
is in Bank.book, and 1073741824 > 970000000. The actual
retained_transfer at 53fba08db has no such cardinality
premise. The same holds for the Dm and hDm fields of
Uniform2752ReaderLog. A large finite domain is sufficient
for these projections.
