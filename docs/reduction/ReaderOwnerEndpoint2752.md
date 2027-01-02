# Transfer the actual snapshot to the mixed endpoint

W21.192 at 5bb4e85a6 uses NonceMixedPeer2752 and
NonceEndpointControl2752 at a6327dc84. Use the supplied
ReturnView, EndpointControl and MixedPeer files unchanged.
For r : Snapshot x.p and a : r.AtOffer x v i derive

~~~lean
r.Returns i
r.height = height x.p
∀ z, Hot r.after z ↔ z ∈ r.kept
~~~

Unpack a.run. The retained CallbackAt supplies the height and Done
for ReturnView. Assemble Returns from flags, links and halfAt
exactly as in Snapshot.returnRun with the specified callback.
The OwnerView supplies hot. For Live.PairedHit x u b i j use
mixedPeer and mixedControl with r.covered a.real. Hence r.Returns j
and both present and pick agree with Ordered.endpoint x.p b j,
whose coverage follows too. This uses no typing on j. With place
x.p = p rewrite p before applying these conclusions.
