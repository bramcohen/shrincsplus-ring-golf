# Installed witnesses for CERT.2.2 and CERT.2.3

Source checked at integration-0101 `752b4c1cab`. The census crosswalk
in `SignLogCompletenessRisks2752.md` identifies the witnesses already
used by `SignLogS11Complete2752.completeOfCappedRows`.
`SignLogCompleteAssembly2752.installed_completeness` uses
`installedCompleteOfPhysicalOwners`, which calls the capped route.
The new declarations expose individual witnesses consumed by that route.

## CERT.2.2

Use the following type in `Alias29.U2752.LostBound`.

~~~lean
theorem keygen_empty_root_witness (sk : SecretKey) :
    ∃ (D : Finset Query) (x : ∀ j : Site, Draw (D → BitVec 256) j),
      footprint (liftM (KeygenTie.plan.lost sk) : OracleComp World Bool) ⊆ D ∧
      (∀ g, evalWithAnswerFn (extend D ∅ g) (KeygenTie.plan.tree sk) = none →
        EmptyRoot x g)
~~~

Take `D_lost KeygenTie.plan sk` and `draws_lost KeygenTie.plan sk`.
The footprint inclusion is `covers_lost`. The implication is
`onMiss_lost KeygenTie.plan KeygenTie.narrow sk (KeygenTie.model sk)`.
This uses a miss of the whole plan, including the recovery pass.

Put the witness in `Top2752LostBound`, alongside its producers. The
checklist currently names `Uniform2752KeyFailure`, which is an import
of `Top2752LostBound`. Importing it in the other direction would make
a cycle. The checklist can cite the witness where it is defined.
CERT.2.1 is the named keygen setup dependency. The witness takes only
the secret key.

## CERT.2.3

Use the following interface in `Alias29.U2752` in
`SignLogComplete2752`. The descriptor is data, so it is a definition.

~~~lean
def issued_wire_and_accepts :
    Issued.Wire images2752.sizes.signature Salt Signer.IssueWire.Body ×
      (Message → Salt → Query) ×
      (Hash → Message → PublicKey → Signer.IssueWire.Body → BitVec 256 → Prop)

theorem issued_signing_sound (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
    (key : (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk) :
    Issued.Signing images2752 issued_wire_and_accepts.1 h sk m
      (issued_wire_and_accepts.2.1 m) (issued_wire_and_accepts.2.2 h m pk) (2^25) 15

theorem issued_verify_sound (h : Hash) (m : Message) (pk : PublicKey) :
    Issued.Verify images2752 issued_wire_and_accepts.1 h m pk
      (issued_wire_and_accepts.2.1 m) (issued_wire_and_accepts.2.2 h m pk)
~~~

Here `Salt` is `Alias29.Contest.SaltWire.Salt`. For .1 use the
tuple `Signer.IssueWire.wire`, `Issued.SplitSalt.ask`,
`Signer.IssueWire.accepts`. Its wire is typed at the equal signature
size. For .2 apply `SignerLog.CapIssue.installedStatement` directly
at the displayed arguments and key output equality. `SignerLog.sub`
reduces to `images2752`, and the tuple projections reduce to the
same wire, query and acceptance predicate.

For .3 unfold the tuple and use `Signer.IssueWire.verify h m pk`.
`Issued.Verify` uses just the signature size, verifier image and
verifier initial state. Legacy and log submissions coincide at those
projections. This is the same instantiation as the verify argument
in `completeOfCappedRows`. No hypothesis on the public key is used.

The source import graph allows `SignLogComplete2752` to import
`SignLogS11Installed2752`. The latter already exports
`installedStatement`, and its import closure contains neither
`SignLogComplete2752` nor `Uniform2752KeyFailure`. The signing and
verify leaves both use .1. Neither requires CERT.2.4 or CERT.2.5.

These are source witnesses for the existing capped path. The certified
values and resource budgets are unchanged. Build and axiom validation
belong to the bundled VM run.
