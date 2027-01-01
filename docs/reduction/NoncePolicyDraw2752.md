# A draw before the concrete spec (R.13.7)

This instantiates NonceReleaseColumns2752 without importing the concrete
population record. Fix input,d,f,hb,Q,sites,inside and MemberTab.
Assume Nonempty R, T.Represents keys, message inclusion, and

    Room (directRows (orderedData d (offerInputs input f)) hb) Q sites.

Fix any policy : RawTable → History size → Query → Bool. Set
dL = {d with release := fun t => policy t.val.2.1.1},
W = winnerOrdered input dL f hb Q, rs = directRows W hb.
Then there exist b and u : PoolReadout (installedDraw rs Q sites b)
a sites (Replicas rs Q sites) with all of the following on this same draw:

* Nonempty (∀ i j, Physical (installedDraw rs Q sites b) a installationSeed sites i j)
* DirectAgreement W hb Q sites b inside u
* UpperRows rs Q sites b (fun z => (u.index z).1)
    (preBasis PoolReadout.raw (fun c => policy (PoolReadout.raw c)))
* AtDraw rs Q sites b inside.

Proof. For any two row families with equal masks and fixed tables,
Template.overlay_eq gives equal placed functions on active points.
Apply congruence to the demand fibre count, leaving supply fixed.
Hence Room transfers. Apply releaseMask and releaseFixedTable to the
ordered data. Ordering commutes with changing release by inspection of
orderedTable, ordinaryVector, cache and quarterExam. Then winnerRoom
for dL and winnerRoom_iff supply b,u, physical sampling and agreement.
For every usable lift directRaw identifies its coefficient table with
PoolReadout.raw at its index. Apply policy to that equality. These two
equalities are exactly the fields needed in beforeSource, so fromColumns
gives the displayed UpperRows on this particular basis. Apply winnerAtDraw.
The policy is fixed before choosing any lift. This argument gives no
authority to transfer hit counts between policies, nor does it produce
the Room hypothesis from an arbitrary physical witness.
