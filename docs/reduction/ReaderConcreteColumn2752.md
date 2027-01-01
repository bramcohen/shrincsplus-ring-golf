# Proof sources for the concrete column law

Leaf R.14.1 is open on integration-0101 at 752b4c1cab. The
working paper is [Carbon3ReaderHyp2Kernel.md](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f9d2350a51d6e28c923d09c6bd20a39735cffc76/docs/reduction/Carbon3ReaderHyp2Kernel.md#13-7-layer-livecount-stability-columnofcounts-and-matchedroom2752-on-directrows-k3k4).
Stage 2 §1.3 gives the count-preserving map on the row subtype for
the concrete DirectData construction. It also gives the fixed-table
identity and the unconditional count comparison needed by the
column law. Section 2 records a finite model test of the route.

## Revision to the physical table witness

The reviewed [counterexample](https://github.com/bramcohen/shrincsplus-ring-golf/blob/cf36b1e41/docs/reduction/ReaderColumnInputs2752.md)
rules out the paper's chosen physical table. At two distinct deep
addresses of the same seed location, installedGate.T returns the
same seed word. The original table can differ at those addresses.
Consequently the original fiber can be inhabited while the physical
fiber is empty. The failure is in allRows. The two lemmas below
depend on coordinate agreement and remain applicable.

The replacement under review uses originalAt with genuine seed and
salt overwrites. Its count proof needs the joint seed and salt
marginal at fixed h. The fixed-table proof must also identify the
ordinary background off the overwrite ranges. The prescribed deep
and gate equalities are available as O.deep and O.gates. The
background identity for the actual row and the concrete producer
remain to be supplied.

Carbon3PosteriorKernelR13 §5.6 at 0193e4ac51 reduces ker_same to
three facts. LogRows.decisions on the shifted tables agree, carryOf
on the original tables agrees, and the message coordinates agree.
These are the concrete targets for the layer proofs.

The shared interpretation of C needs a separate correction.
ReaderConcretePopulation2752 applies paidFocusedCalls to bank
inclusion, but ReaderPaidCylinder2752 defines it with base : Calls D
and a signing input. It uses base.ht3 directly. The concrete
posterior kernel and the column law need the same choice of these
inputs.

The intended conclusion is the one in
[ConcretePopulationSpec.colLaw](../../src/ReaderConcretePopulation2752.lean),
with the concrete selector, kernel, live predicate and fresh template
and without a supplied ConcretePopulationSpec. That structure already
contains the proof obligations this leaf must discharge. The only
checklist premise for this leaf is R.13.2.2.

| Paper step | Supplier on 752b4c1cab | Proof still needed at the call site |
|---|---|---|
| fixed | Template.fixedTable | Identify the installed gate table of the concrete fresh template with physical. |
| allRows | [DecodedKernel](../../src/ReaderConcreteKernel2752.lean) and [installed genuine reads](../../src/SignLogInstalledGridGenuine2752.lean) | Count the full auxiliary seed and salt marginal. Exchange the genuine coordinates with those values and account for every decoder slot. |
| L1 | [freeP](../../src/ReaderPlaceFill2752.lean) and installed genuine reads | Prove the physical table and the original row table agree on the free coordinates. |
| L2 | [labels_eq](../../src/ReaderInstalledDeep2752.lean) and [phiShift](../../src/ReaderQuarterShift2752.lean) | Apply deep label stability to the quarter-masked tables used by deepZeros. Identify the common cell permutation and the transported agreement set. |
| L3–L5 | [pinnedRow and directSource](../../src/Uniform2752NonceDirectCache.lean), [extra_scan_fixed and queryList_and_eval_eq](../../src/ReaderFocusedFoot2752.lean) | Derive the protected query sets for the concrete row and identify the resulting scan, walk and packet fields. |
| L6 | [focused_replace and focusedFoot_same](../../src/ReaderFocusedFoot2752.lean) | Supply agreement on the actual focused footprint and prove that recomputing the row preserves liveness and the mask. |
| L7 | [message_eq](../../src/ReaderInstalledMessage2752.lean), [DecodedKernel.fiberEquiv](../../src/ReaderConcreteKernel2752.lean) | Extract the local exclusion from N0 in message_eq, using Template.mask and freeP. Show equality of the concrete posterior weight at the decoded value. Move to the corresponding slot of the new table. |
| Count and column | [columnLaw_of_fiber_shift](../../src/ReaderMenuMaskStable2752.lean) | Supply the concrete projBase, fixed, allRows, phys_on_A, ker_same and shifted_live proofs. The injection and conversion to ColumnLaw are already written. |

The abstract injection in neon-2's 16e5c1846 combines the last
three inputs to establish the live count inequality. In the current
integration source, colLaw passes the corresponding structure
fields directly to columnLaw_of_fiber_shift. For the concrete
proof, the new slot comes from the fiber equivalence after
establishing ker_same. Equality of the natural slot numbers is
unnecessary.

R.13.2.2 names posterior_kernel_same_and_rows in the checklist.
ReaderConcreteKernel2752 currently supplies the generic decoder and
the abstract transport helpers. The proof of R.14.1 needs the
concrete kernel expression and its arguments so that equality of
the preserved inputs proves ker_same. It also needs the actual
live_fresh, Q_fresh and physical definitions to phrase shifted_live.
This is an evidence and interface map for the paper already written.
It introduces no theorem or additional checklist premise.

## L7 protected coordinate lemma

In the namespace of ReaderInstalledMessage2752, with its existing
variables, state the reusable intermediate fact as follows.

```lean
theorem message_off_gate (a : Attached d S h sk G)
    (q : Query) (low : q.2.toNat % 256 = 3) :
    q ∉ N0 G.Δ (N1 G.fams) ∧
      q ∉ (d.R S h).cells ∧ q ∉ (d.upper h).cells
```

This is the initial segment of message_eq. The recorded and upper
low-byte restrictions rule out membership in their cell sets.
gate_none_low then rules out a gate at q. To rule out N0 membership,
rewrite by a.families and apply not_mem_N0. The deep case has low byte
231 by deep_low and deepAt_some. The gate case contradicts the
absence of a gate. Return these three facts. In message_eq, use
the three projections where the current proof uses off, hr and hu.
The rest of message_eq is unchanged.

For a message query in the finite domain, specialize with msg_low.
Unfolding Template.mask reduces free-mask membership to membership
in freeP. That set is a filter of N0, so the first conclusion rules
it out. By the definition of overlay the message coordinate keeps
the original value. The concrete posterior kernel application still
requires the installed gate to be identified with the attached gate.

## L2 agreement after the quarter permutation

Write `D` for the finite coordinate set, `S` for the label seeds,
`h` and `g` for the original and modified tables, and `A : D → Prop`
for the changed coordinates. Abbreviate the two hashes
`extend D ∅ (PM.mask h)` and `extend D ∅ (PM.mask g)` by `H` and
`G`. If for every non-out, non-seed location `l`,
`H (packet (U S H) l) = G (packet (U S H) l)`, then
`labels_eq S H G` gives equality of the entire label functions.
Evaluate this equality at the two locator coordinates defining
`QuarterShift.deepZeros D S`. This identifies both cell permutations.
It suffices to prove agreement on those required packet queries.
The entire masked tables may differ.

The resulting exact interface, with `Loc`, `Ring`, `isQuarter` and
`ringQuery` from ReaderQuarterShift2752 and local namespace aliases
`QS` for QuarterShift and `DI` for Installed, is as follows.

```lean
theorem phiShift_agree_off
    (D : Finset Query) (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (h g : Tables D) (A : D → Prop)
    (packetAgree :
      let H := extend D ∅ (Uniform2752.Reader.PM.mask h)
      let G := extend D ∅ (Uniform2752.Reader.PM.mask g)
      ∀ l, DI.form l ≠ .out → DI.form l ≠ .seed →
        H (DI.packet (DI.U S H) l) = G (DI.packet (DI.U S H) l))
    (off : ∀ q, ¬ A q → h q = g q)
    (q : D) (hq : ¬ A (QS.cellSwap book (QS.deepZeros D S h) q)) :
    QS.phiShift D book S h q = QS.phiShift D book S g q
```

Unfold phiShift and rewrite the right-hand permutation using the
common deepZeros. Apply off to the resulting source coordinate.
At the concrete call site, A is the original free mask and g is
the overlay. This lemma leaves the concrete packet exclusion and
the exclusions for each focused footprint query to the layer proof.

## L6 direct reads through an auxiliary completion

[NonceOverlayCarry2752.md](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7eb999adb9/docs/reduction/NonceOverlayCarry2752.md)
proves stability using an auxiliary completion. In particular, a
genuine salt cell is outside freeP, so the overlay retains the
member word there. The member word and the installed salt can
differ. To invoke the installed read law, use a new completion
which uses the installed word outside freeP.

The exact direct-query specialization in the existing DirectGate
namespace and context is

```lean
theorem read_of_agrees_off_free (a : Attached d S h sk G)
    (hb : Bank.book ⊆ D) (fixed : Fixed d) (g : Hash)
    (agree : ∀ x ∈ D, x ∉ freeP G.fams G.Δ G.sk → g x = h x)
    (direct : Direct q) : g q = h q
```

Write H x for g x at free cells and G.T x elsewhere. This satisfies
Keeps by reducing the conditional. The direct query belongs to D
by Bank.included and the first field of Direct. At a free direct
query the read of H equals the read of g, and DirectGate.read
gives equality to h. For the nonfree query apply agree. This
transcribes the direct half of the paper. The scheduled half uses
TopReplay.scheduled in Uniform2752NonceBuilderSchedule from the
normalized branch and needs that supplier on the common base.

## L2–L5 after the physical witness repair

[ReaderColumnRepair2752.md](https://github.com/bramcohen/shrincsplus-ring-golf/blob/9788209e454d5c69500f7579f2da6d12ed6acd42/docs/reduction/ReaderColumnRepair2752.md)
keeps the installed gate unchanged. Its L2 uses the attached gate's
prescribed deep packets. In the ReaderInstalledRead2752 context,
with a included and keep and cover omitted, extract

```lean
theorem deep_packet_prescribed (l : Loc) (ok : form l ≠ .out)
    (ns : form l ≠ .seed) :
    let c : DCell := (l, operands (U S h) l)
    let q := deepQuery c
    deepAt G.Δ q = some c ∧ kind G.Δ c.1 ≠ .seed ∧
      c.2 = gen G.Δ c.1 ∧ q ∉ N0 G.Δ (N1 G.fams)
```

The proof is the existing initial segment of readDeep. The attached
layer identifies kind and gen. Decode c at q, then use not_mem_N0.
A free deep decoding would have to be c, where nonseed and gen
exclude both disjuncts. Gate disjointness excludes the gate case.

For the mask comparison the following pointwise lemma suffices.

```lean
theorem mask_deep_query {D : Finset Query} (t : Tab D)
    (c : DCell) (mem : deepQuery c ∈ D) :
    mask t ⟨deepQuery c, mem⟩ = t ⟨deepQuery c, mem⟩
```

If a quarter ring encoded the same query, take the natural value
of its second component. Encoding equality and the ring packet
bound identify r.packet with cellVal c. The extracted row field is
one by ring_row and is at least two by deep_row. Thus PM.mask uses
the input table. With packet exclusion above, the overlay agrees
at each required packet. Apply phiShift_agree_off from L2.

L3 uses read_of_agrees_off_free with the directFixed field of the
attached direct plan. For the scan half of L4, in TopReplay with a
and hb included, lift scanRead as follows.

```lean
theorem scanRead_of_agrees_off_free
    (held : ∀ q, keptScan r h q → d.keep q ∧ d.fixed q)
    (g : Hash)
    (agree : ∀ x ∈ D, x ∉ freeP G.fams G.Δ G.sk → g x = h x)
    (q : Query) (mem : keptScan r h q) : g q = h q
```

The domain proof in scanRead puts q in D via its actual-upper
header. Use the same auxiliary completion as for the direct query.
At a free cell apply scanRead to H. At a nonfree cell use agree.
The later scheduled composition requires the normalized supplier.

L5 separates the three serial root reads from the column's scan
identification. In the ReaderInstalledKey2752 namespace state

```lean
theorem rootCells_packet_congr {h g : Hash} {p : Node × Node}
    (agree : ∀ q ∈ rootCells h p, g q = h q) :
    rootCells g p = rootCells h p ∧ packetKey g p = packetKey h p
```

The first read produces the address of the second and the second
produces the address of the third. Agreement on the original three
addresses transports them in order. Expanding rootCells uses the
first two equalities. Expanding packetKey to the root computation
uses all three, exactly as in actualPacket. Once the actual scan
pair has been preserved and the rootCells agree, substitute the
packet key equality into treeAt with the same coin. The concrete
attachment and protection of those root cells are still required.

The packet agreement premise of phiShift_agree_off can now be
stated directly in ReaderInstalledRead2752's context.

```lean
theorem masked_deep_packet_agree (a : Attached d S h sk G)
    (t g : Tab D) (hash : h = extend D ∅ t)
    (cover : ∀ c, deepQuery c ∈ D)
    (agree : ∀ q : D, q.val ∉ freeP G.fams G.Δ G.sk → t q = g q)
    (l : Loc) (ok : form l ≠ .out) (ns : form l ≠ .seed) :
    let Ht := extend D ∅ (mask t)
    let Hg := extend D ∅ (mask g)
    Ht (packet (U S Ht) l) = Hg (packet (U S Ht) l)
```

On every deep cell, extend of the masked table agrees with extend
of the input by cover and mask_deep_query. Use labels_eq to
identify U S h with U S Ht. The packet used in the conclusion
is therefore the prescribed packet of the attached gate. Apply
deep_packet_prescribed and use the Nfree filter to rule out freeP.
The agree premise gives equality of the two table coordinates.
The mask lemma transports that equality to Ht and Hg.

### L4 scheduled reads and L5 root read agreement

The scheduled read proof on the normalized branch is the chain-query
part of trueLeaf on the common base. It can be transcribed directly
in TopReplay with a and hb included.

```lean
theorem mixed_agrees_off_free
    (pack : d.chainPacket = (UpperWalk.undo r h D).packet hb)
    (g : Hash)
    (agree : ∀ x ∈ D, x ∉ freeP G.fams G.Δ G.sk → g x = h x)
    (q : Query) (mem : q ∈ queryList (mixed r h) (allTrees 0)) :
    mixed r h q = mixed r g q
```

For an unclassified query, both mixed hashes use rawRef r. For a
chain query, recover the chain packet from pack and use
UpperWalk.fixed at the given query list occurrence. This makes
the upper cell prescribed, exactly as in trueLeaf. The query
belongs to D by UpperWalk.bank. Outside freeP apply agree. Within
freeP use the auxiliary completion and upperRead. The equality
of the mixed reads and scanRead_of_agrees_off_free give the two
premises of extra_scan_fixed on the top-leaf list.

For L5 use the attached gate and protection of the original root
footprint. In ReaderInstalledRoot2752's namespace state

```lean
theorem rootRead_of_agrees_off_free (a : Attached d S h sk G)
    (hb : Bank.book ⊆ D)
    (p : Node × Node) (held : ∀ q ∈ rootCells h p, d.keep q ∧ d.fixed q)
    (g : Hash)
    (agree : ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → g q = h q) :
    ∀ q ∈ rootCells h p, g q = h q
```

The original rootRead proof puts the query in D from the upper
header response. At a free root query use rootRead on the auxiliary
completion. At a nonfree root query use agree. This supplies the
exact premise of rootCells_packet_congr.
