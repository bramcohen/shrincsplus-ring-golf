# A single ordinary table for every use of a matched member

This supplies the interface change in [PoolTransport](PoolTransport2752.md).
Use the installed files at `0254befc1` on `bramcohen/astra-w22-nonce`.
Keep Member, its eligibility proof and the entire carrier unchanged.
Introduce one parameter tab : Member F T a D R → Tables D. The point
of a separate parameter is that the matched row need not itself be
an old eligible member. In particular do not apply the old membership
proof to the image of the permutation.

## Gate statement

Take the variables, namespace and opens of ReaderInstalledSource2752
after the definition of Attached.full. The following declarations are
independent of the matching law.

```lean
variable (tab : Member F T a D R → Tables D)

def sourceWith : GenuineSource F T a D R Empty V where
  recordAt u := (rows u).menu.ordinary (rows u).seed (extend D ∅ (tab u))
  seedAt u := (rows u).seed
  saltAt u := (rows u).salt
  tree u := (rows u).tree
  labels _ x := nomatch x.1

theorem agreeWith (u : Member F T a D R) :
    (fun q : D => ((sourceWith rows tab).recordAt u).Δ.bg q.val) = tab u

theorem attachedWith (u : Member F T a D R) (i j : Half) :
    Attached (rows u).menu (rows u).seed (extend D ∅ (tab u)) (key i j)
      (((sourceWith rows tab).template sites).gate u i j)

theorem expandedWith
    (ω : {o // (((sourceWith rows tab).template sites).expanded n back).usable o})
    (i j : Half) :
    let P := (sourceWith rows tab).template sites
    let t := (P.link n).symm ω
    Attached (rows t.1).menu (rows t.1).seed (extend D ∅ (tab t.1)) (key i j)
      ((P.expanded n back).gate ω i j)
```

Here rows is the Row-valued variable of the original source section.
Declare sites before attachedWith and the finite R instance, n and
back before expandedWith as in that file. For agreeWith evaluate at
q and reduce extend on q.property. For attachedWith the first five
fields are reflexive by Menu.ordinary and GenuineSource.template.
For seeds use installed_seed on this record with D, key i j, the
site inclusion, u.val.2.1.1, seed and salt. This theorem does not
inspect the origin of the background hash. For expandedWith put
t = (P.link n).symm ω and apply Attached.full to attachedWith at
t.1, with the second projection of

    swapCells t.2.1 (P.decode i j t.1 t.2.2.1).2.

The product coordinates here are the table of refill words and
the spare index. Neither is the ordinary table. In particular the
split, swap and their inverses have the same definitions and proofs
at the new P. The cardinality of its spare is computed anew.

## Construction at a matched member

Write e = π u.val for the match of ReaderPoolLaw2752 §3. Take
tab u = e.2.2.1 and g u = extend D ∅ (tab u). Use the decoded
signed datum at e. Fix u. The tuple used by every producer is

    (u.val.2.1.1, coinAt T a D R u.val, tab u, decoded e).

It equals the corresponding tuple at e by the raw and coin
projection equalities and two reflexivities. The raw projection
here is the value of the raw ticket. The coin component is the
actual private tape, obtained by applying the same decoder to the
equal tickets. This is joint equality before any projections are
fed to other functions.

The substitution rule for a dependent chain is as follows. If
x = y in the tuple type, an output type B depends on that tuple
and k : ∀ t, B t, then Eq.rec (motive := fun t _ => B t) (k x) h
equals k y for h : x = y, by eliminating h. For multiple outputs
form their dependent sum first and use this rule once. This avoids
comparing list positions living in unrelated lists. If a stage
adds a proof of a proposition at the same data, proof irrelevance
identifies it. No equality of independently chosen data witnesses
is implied. The construction uses one fixed selector and one fixed
choice of the entire record at e.

Apply this rule in the following order. Every reference to the
ordinary hash in these definitions uses g u, even if made through
an intermediate definition.

1. In Uniform2752NonceTopInstalled use TopReplay.normalized and
   keptScan at the raw projection and g u. Use the resulting option
   for scanInput before applying getD. Add the same held addresses
   to both keep and fixed.
2. In Uniform2752NonceVectorRanks form the vector at p from
   ordinaryZeros of that seed, g u and p, then Count.vectorAt with
   g u. In Uniform2752NoncePoolFields select rules by raw and coins,
   the cache by these vector reads and hide by grantHide at g u.
   Uniform2752NonceGrantSource resets hide, so its grantInput must
   use the same g u too. Use tab u in sourceRows when calling
   MenuSource.build. Apply MenuSource.column at this very table.
   In the examined and recorded arguments instantiate the local
   hash with g u, including the packet and ring reads.
3. In ReaderInstalledCompiled compute rootCells and packetKey from
   g u and the selected pair. Compile treeAt with the original coin
   projection. In ReaderInstalledExpanded call atHash with g u.
   The resulting Row function supplies rows of sourceWith above.
   The tuple equality now identifies the pre-expansion template
   with the desired fresh one at e, including GenuineSource.template's
   raw overwrite. Thus the two masks and the two fixed tables agree
   by congruence. This transports the **live** overlay hypothesis
   of PoolTransport given the fresh experiment's live equality.
4. At the expanded gate, use expandedWith and lastKeeps. The proof
   of memberDigest in Uniform2752NonceGrantMessages applies message_eq
   with messages and msg_low, giving equality of the actual trial
   digest with g u at that address. Use the same attachment for
   upperTransport and the gate ranks. The scan comparison uses
   installedCoeff, whose raw value is unchanged, and TopReplay.optional
   with both keep and fixed proofs from step 1. Under the resulting
   scanAt, rootRead uses the two added rootCells proofs from step 3.
   actualDefaultPacket then identifies drawKey with packetKey at g u.
   The coin witness in SignedRow.grid is unchanged. For signingMatch
   pair OnDraw with expandedWith, saltFull, the salt and message
   inclusions and the active equation. This gives Match at g u.

The last step uses query-specific agreement, not equality between the
actual trial oracle and g u. In particular coefficients use the raw
ticket. The claims depend on the same scan, coverage, eligibility and
fresh preparation premises as the installed route. They do not prove
those premises. With tab u = u.val.2.2.1 the changed definitions reduce
to the original ones. With the matched choice the old equality agree
is replaced by agreeWith everywhere, including downstream statements
that mention the background table explicitly.
