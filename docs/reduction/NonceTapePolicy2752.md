# Release from the raw table and private tape (R.13.7)

ReaderPosteriorLookup2752 ends with a raw-only policy. The sampling
argument extends to every fixed

    policy : RawTable → Coins → History size → Query → Bool.

For d, f, input, hb, Q, sites, inside as in NoncePolicyDraw2752, set

    dL := { d with release := fun t => policy t.val.2.1.1 (coinAt T a D R t.val) }
    W := winnerOrdered input dL f hb Q
    rs := directRows W hb
    L := fun c => policy (PoolReadout.raw c) (PoolReadout.tape c).

Then tapePolicyDraw has the same Nonempty R, T.Represents keys,
message inclusion and Room (directRows (orderedData d (offerInputs
input f)) hb) Q sites assumptions as policyDraw. Its conclusion is

    ∃ b, ∃ u : PoolReadout (installedDraw rs Q sites b) a sites (Replicas rs Q sites),
      Nonempty (∀ i j, Physical (installedDraw rs Q sites b) a installationSeed sites i j) ∧
      DirectAgreement W hb Q sites b inside u ∧
      UpperRows rs Q sites b (fun z => (u.index z).1) (preBasis PoolReadout.raw L) ∧
      AtDraw rs Q sites b inside.

Indeed releaseMask and releaseFixedTable take any function of the member.
Use them as in roomWithPolicy for this particular function. Thus winnerRoom
again supplies the joint b,u. At a usable z write t for the indexAt row and
c for (u.index z).1. The directRaw equation identifies the first argument of
the policy. SignedRow.memberTape gives coinAt T a D R t.val = B.coins z.1
for B the installed draw. PoolReadout.tapeAt gives B.coins z.1 = PoolReadout.tape c.
Substitution identifies the entire release function at t with L c.
Hence beforeSource and fromColumns give UpperRows for this same u, and
winnerAtDraw finishes. Neither the selected member table nor the ticket
index is assumed recoverable from the private tape. As before this
supplies no transfer of charges for a change of release policy.
