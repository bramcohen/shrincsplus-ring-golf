# Proof sources for the concrete column law

Leaf R.14.1 is open on integration-0101 at 752b4c1cab. The
working paper is [Carbon3ReaderHyp2Kernel.md](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f9d2350a51d6e28c923d09c6bd20a39735cffc76/docs/reduction/Carbon3ReaderHyp2Kernel.md#13-7-layer-livecount-stability-columnofcounts-and-matchedroom2752-on-directrows-k3k4).
Stage 2 §1.3 gives the count-preserving map on the row subtype for
the concrete DirectData construction. It also gives the fixed-table
identity and the unconditional count comparison needed by the
column law. Section 2 records a finite model test of the route.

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
