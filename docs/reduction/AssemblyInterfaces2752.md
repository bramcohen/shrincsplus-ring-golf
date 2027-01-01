# Assembly interfaces for the capped signer and installed reader

This source audit follows [the assignments in issue 604](https://github.com/bramcohen/shrincsplus-ring-golf/issues/604).
The reference checkout is `3bcb09729a`. The revisions below are separate snapshots.
Each verdict concerns the indicated binder only. FITS means the result type matches
by inspection, FITS-WITH lists the premises needed to produce it, and MISMATCH
identifies a difference that prevents direct application. No verdict establishes
that the files build together or advances a checklist stage. Numerals in Lean
expressions are source constants. No package measurements or forecasts are made.

## CERT.3.2.7 at the live cut

Use the namespace `Alias29.U2752.LogCap.Price` and write
`x g := ((m,g) : Sample D)`.

* **Tail, FITS.** Compare `SignLogCapMomentClosing2752` at `f17097834f`
  with `SignLogCapMomentTail2752` at `b8c7e4d29b`.
  `closing_concrete (D := D) sk m i j r0` has the following
  `tail_concrete.hclosing` type.

  ```lean
  ∀ g t, r0 g → t < CYCLE_LIMIT → runOpen sub sk (x g) t →
    (runState sub sk (x g) t).pc = 0x136c →
    (¬ LogCap.Active (i + 1) j.val ∨ ¬ LogCap.Active (i + 1) (j.val + 1)) →
    ∀ n', t ≤ n' → runBlocks sub sk (x g) n' = runBlocks sub sk (x g) t
  ```

  The supplier snapshot still needs the reported `SignLogImage2752` import
  and closure of the unnamed section.
* **Unread, FITS-WITH.** At `b8c7e4d29b`, let `L g` be
  `liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i (x g) = some j`
  and `U g` be `scanQuery sub sk i (x g) ∉ callsG sk m g (cutT sk top m tree0 mark0 i g)`.
  Unfolding `callsG` gives exactly the execution in `cut_hinv.hunread`,
  whose type is `∀ g, L g → U g`. The supplier `hunread_of_gaps` gives
  `L g → U g` after taking `EntryGap sk top m tree0 mark0 g` and
  `StepGap sk top m tree0 mark0 g`. Both remain gaps on live samples.
  Given those proofs use `fun g hl => hunread_of_gaps (entry g hl) (step g hl) hl`.
* **Key, FITS.** At `10dc3c878d`, `Top.root_scanFull_tree sk` supplies
  `TreeQuery.Tree (Top.root Top.scanFull sk)`. Use this as the tree argument of
  `hkey_of_tree` at `daccda9b5`. For that top, the result after applying
  `m i` is exactly `cut_hinv.hkey` at `b8c7e4d29b`,
  `∀ g : D → BitVec 256, scanQuery sub sk i (x g) ∉ keyRead top (x g)`.
  A different top still needs its own tree proof.

## CERT.3.2.6 at the fresh stages

**MISMATCH across revisions.** The stage suppliers at `4c3706104e` use
`transcript s sk tree mark i`. The consumer at `b3a4551ff4` uses
`transcript s sk tree mark top i`. Use the latter revision for both files.

**FITS-WITH at b3a4551ff4.** Compare each `hstageK_of_coupling` result in
`SignLogCapMomentStages2752` from its final `let R := blockRate` to the proof
delimiter with the corresponding `hfresh_w_concrete` binder in
`SignLogCapMomentFreshConcrete2752`. Measured by removing whitespace and
outer binder delimiters, all four result expressions agree. The first three
need abstraction over the indicated fiber.

| Binder | Fiber | Cost | Success value | Bound coefficient |
|---|---|---|---|---|
| hstage0 | ∀ d₀ for τHT0 | costOwn | priceQ 154 | y0AtWidthQ j w |
| hstage1 | ∀ d₁ for τHT1 | costHT0 | y0AtWidthQ j w | y1AtWidthQ j w |
| hstage2 | ∀ d₂ for τHT2 | costHT1 | y1AtWidthQ j w | y2AtWidthQ j w |
| hstage3 | scan transcript c | costHT2 | y2AtWidthQ j w | y3AtWidthQ j w |

Every stage needs `hcouple`, `hhard`, `hbad` and `hfail`. The last three
also need `0 ≤ b` and `b ≤ htResidueDensity`. Stage 3 needs `hsub` because
its right side counts the transcript with `PhysSelect.kind mk fs (g q₀) = .fresh w`.
The matching results leave those premises open.

## CERT.2 and CERT.8

**Completeness, FITS.** At `7a48330966`, `SignLogOwnerComplete2752`
declares `images2752_complete_capped : images2752.Completeness` without
binders. The proof passes `InstalledRows.physicalOwners` to
`installedCompleteOfOwnerRows` at `∀ sk m, InstalledRows.OwnerRows sk m`.
Follow `SignLogS11Owner2752` into `SignLogS11Complete2752.completeOfCappedRows`
to see which arguments reach `images2752_complete_log`.

* At `dedf8776f6`, write `w, q, a` for the components of
  `issued_wire_and_accepts`. After the key output equality the signing
  result is `Issued.Signing images2752 w h sk m (q m) (a h m pk) (2^25) 15`.
  Verification gives `Issued.Verify images2752 w h m pk (q m) (a h m pk)`.
  These match the installed issue and verify arguments. The assembly
  already uses `CapIssue.installedStatement` and `IssueWire.verify` directly.
* In `Top2752LostBound`, `LostBound.keygen_empty_root_witness` packages
  the domain and dependent draws existentially for each key with coverage
  and the empty-root implication. The consumer takes the domain function,
  coverage, draws and implication separately. Choosing witnesses suffices.
  The installed path uses `D_lost`, `covers_lost`, `draws_lost` and
  `onMiss_lost` directly, using `KeygenTie.model` for the last argument.

**Termination, FITS-WITH.** At `49d6ba9366`, take
`z := initialState sub .sign x`. In `SignLogCapTotalTermination2752`,
`witness_of_walk` uses the same tree and mark for every component of `Witness h x`.

| Supplier | Result needed |
|---|---|
| `BootProof.packed_metered x.1 x.2 h` | `∃ tree mark, FixedSegment image h (PackedTopBack z tree mark) (Signer.Entry.treeState z) 609051 7299987591` |
| `lower_supply z tree h mark` | `∀ i j l, CountedSupply z tree h mark i j l` |
| `OwnerStart.owner (walk tree mark top i j)` | `OwnerWithDecode z tree h mark i j` |

The first row uses the definition of `tailEntry` and pair eta. The last
requires `OwnerStart.Walk z tree h mark i j`. The remaining binders of
`termination_of_walk` are `KeyEvidence images2752 A` and
`∀ h x, WalkAtTop h x`. Its result `SignerLog.sub.Termination` fits
`images2752.Termination` because both definitions use the same images.

## R.13.3 at the installed reader

At `0f43ad445d`, `remainingReaderHypotheses_of_spec` consumes
`ConcreteDirectSpec a Q low hi sel proj S` and produces
`RemainingReaderHypotheses a Q sel proj S`. Distinguish the record
from the local value `issuedEv` in its body.

* **FITS-WITH for h_excl.** At each usable row and message, specialize
  `maskExcludes_of_stageFailure` to the run trial, accepted predicate and
  signing pair at lines 152–157 of `ReaderInstalledSuffixBill2752`.
  This yields `OpeningWinner.MaskExcludes w accepted pair m` only after
  proving that picking p and failing at f imply
  `∀ v, addrEq f v p → ¬ accepted v`.
* **FITS for issuedEv.** With `S.memberTab`, `issuedEvidence_of_direct`
  yields `IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q)`.
  The record must supply `h_catalog`, `h_act_sub`, `h_excl` and `h_prod`.
* **MISMATCH for arbitrary S.** At `d288a6bc05`, the first projection of
  `winnerEvidence` gives evidence for
  `paidOrderedRows (winnerData input d f hb Q) (offerInputs input f) hb Q`.
  Using it requires identifying that family with `S.rows` and matching
  the member table, sites, back and trial inclusion. The second projection
  gives `PaidInactiveSuccess`. The spec still needs `ProducedAgreement`.

## CERT.ASM

At the reference checkout `images2752_certificate` in `Assembly2752Limits`
requires key, signing and average evidence plus security. The alternate
`images2752_certificate_of_inputs` in `SignLogCompleteAssembly2752`
at `7a48330966` fills the fields in `ShrincsGolf/Statements.lean`
and returns `ShrincsGolf.Certificate images2752 502029`.

**FITS-WITH.** That alternate route still needs reader inputs across
the admissible range, low and heavy inputs, the signing moment bound
and `∀ h x, LogCap.Local SignerLog.sub h x`. A termination proof fits
the final field. It does not supply the local run argument of this
assembler. Given a closed result, `⟨502029, proof⟩` supplies the
existential checklist target.

## Integration on the January bundle

The [conditional certificate and adapters](https://github.com/bramcohen/shrincsplus-ring-golf/pull/623)
target the integration bundle because this snapshot of main lacks
`SignLogCompleteAssembly2752`. The [input list](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c476312a8c23640a79e2b03b5603fad90906f2a2/docs/reduction/CertificateInputs2752.md)
records the supplier names and the two probes at that revision.

* `Uniform2752Certificate2752.images2752_certificate` fixes the verifier
  bound at `502029`. It needs signing price, reader inputs, common rows,
  the terminal comparison, the joint bound and the owner walk.
* `Uniform2752Certificate2752.certificate_reduced` uses the load checks
  for both retained premises. It still needs the sheet trace proofs,
  reader inputs, joint source and pair estimates, and the offer and down
  transitions. The corrected owner invariant allows the entry witness
  to change on resume.

For validation, build `Uniform2752Certificate2752` first and
`Uniform2752CertificateReduced` with the full tables. The latter probe
stopped before elaboration at ten excluded tables, measured with
`tools/build.py` on `8693f9d98a`. Neither a successful import check nor
an axiom report alone closes the remaining theorem arguments.
