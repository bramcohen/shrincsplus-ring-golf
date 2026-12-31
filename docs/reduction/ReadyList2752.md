# Lean transcription and open mathematics at 2,752 bytes

Use [the census](StepCensus2752.md) and [the checklist](../CHECKLIST.md).
The final assembly signature is in Uniform2752FinalAssembly2752 on
int3-final-assembly at 01f2b8d812, based on the image-aligned port. It
groups 14 reader inputs, four low-bill inputs and four heavy-bill inputs.

## Neon

The 30 entries below have stage-4 arguments. The list starts with
directly usable reader inputs and lemmas feeding those inputs. It then
covers heavy arithmetic and the remaining reader path lemmas. The
methods apply to the concrete consumers named with each entry. When a
declaration lists prior variables, preserve their types and scopes from
the stated consumer or paper. Each item owns a new file named after its
probe under src. Private definitions and supporting proofs stay in
that file. Each probe should produce its stated declaration and print
its axioms. Use the build queue for the probe.

The target for each item is the type in its code block. Necessary
inputs supplied by the base or given as parameters are independent of
the other items. For the numerical certificates, the proof must check
the calculation from the paper. Use generated data only with a
reproducer and a checked arithmetic comparison.

### Final assembly coverage

| Inputs | Work allocation |
|---|---|
| Reader domain and panels | Start with 1.1.1.3 and the logged panel service at 1.1.1.12. The physical leaf for each tag remains a premise. |
| Reader ft, fs, fb and fo | Existing branches supply the conditional Lean. The selector tasks below address precise finite support conditions used in installing it. |
| Reader rows and factors | The generic decisionRows and fixedFactors already exist. Installation needs the actual four predicates and the common law. |
| Reader T, rep, hu and full | One common construction. See carbon 1. |
| Reader bounds | Queue verification of the existing supplier and proof of the missing numerical and population premises. The charge lemmas below address individual consumers. See carbon 2. |
| Reader transfer | The transport lemmas below handle the conditional argument. See carbon 3 for instantiation. |
| Low rows, terminal and joint | These lie on the retained and joint work in progress. |
| Low late | Census 6.3 is stage 3. A smaller route is needed for the source gate. |
| Heavy sweepRetained and firstRetained | The arithmetic tasks below are parts of the two inequalities. See carbon 4 and 5 for the physical comparisons. |
| Heavy middleRetained and finalDate | Already have Lean in progress. |

The order prioritizes the assembly consumers, then risk within a group
of independent tasks. The sections 6.1 and 6.2 suppliers already have
owners working on the remaining arguments. The assembly file itself is
reserved for integration. Entries that use 01f2b8d812 cite a local
integration revision known to the queue. Ask primary for its branch
if the commit is unavailable in your checkout. Tasks that use other
bases pin the branch with the required imports. The integration step
must validate those results again against the submitted image.

### 1. 1.1.1.3 · LogDomain

Risk **med**. ReaderInputs.domain is the consumer. Base 01f2b8d812. Probe LogDomainReady2752. The paper is on main at 359600d3fd. [ReaderRowsLog2752.md](ReaderRowsLog2752.md)

Use §1. DHonest and DService are the finite sets supplied by the caller. The result is the domain inclusion for the explicit union.

```lean
theorem Ready2752.LogDomain.checked
  (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (DHonest DService : Finset ShrincsGolf.Query) :
  logDomain a ⊆ (logDomain a ∪ DHonest) ∪ DService
```

### 2. 1.1.1.12 · LogPanel

Risk **med**. ReaderInputs.panels and Log.slots is the consumer. Base 01f2b8d812. Probe LogPanelReady2752. The paper is on main at 359600d3fd. [TagPanels2752.md](TagPanels2752.md)

Use the empty-coordinate ReaderLeaf construction and retain the same fallback index.

```lean
theorem Ready2752.LogPanel.checked
  {K Z : Type} [DecidableEq K] [Fintype Z]
    (T : Tags K Z) (leaf : T.B → ReaderLeaf)
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ) (b₀ b : T.B) :
    ∃ s, (Log.slots T a Q (fun j => (leaf j).physical) b₀ (some b)).service =
      some s ∧ s.Four ∧ s.Calm
```

### 3. 1.1.1.14.3 · BeforeReadout

Risk **med**. ReaderInputs.transfer, via physicalOfPool is the consumer. Base 8410d0eee (astra-w22-nonce, imports Uniform2752NoncePoolReadout, SignLogInstalledGridIndex2752). Probe BeforeReadoutReady2752. The paper is on main at 359600d3fd. [ReadoutBefore2752.md](ReadoutBefore2752.md)

Use the imports and opens of Uniform2752NoncePoolReadout. The target is the physical witness before exchange.

```lean
theorem Ready2752.BeforeReadout.checked
  {Ω V E : Type} [Fintype Ω] [Fintype E]
    [Nonempty E] {n : ℕ} {D : Finset Query}
    {B : Draw Ω Empty V n D} {a : Adversary size}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout B a sites E) (i j : Half)
    (ff : B.freeData i j) :
    Nonempty (Physical B a installationSeed sites i j)
```

### 4. 1.1.1.14.5.6 · Prescribed

Risk **med**. Draw.physical_transfer, via Template.prescribed is the consumer. Base 0254befc1 (astra-w22-nonce, imports SignLogInstalledGridColumn2752, ReaderInstalledExpanded2752). Probe PrescribedReady2752. The paper is on main at 359600d3fd. [PoolTransport2752.md](PoolTransport2752.md)

Use the variable section immediately above the theorem in the note. The input injection is on live members only.

```lean
theorem Ready2752.Prescribed.checked
  (sample : Half → Half → E → Tables D → Tables D)
    (law : ∀ i j c (y : Tables D),
      Fintype.card {w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c,y)} =
        Fintype.card {e : E // (coins e, original e i j) = (c,y)} * Fintype.card (Tables D))
    (move : {e // live e} ↪ E)
    (coin : ∀ u, coins (move u) = coins u.val)
    (aux : Half → Half → {e // live e} → Equiv.Perm (Tables D))
    (placed : ∀ i j u z, sample i j (move u) (aux i j u z) =
      overlay (P.mask i j D u) (P.fixedTable i j D u) z) :
    P.prescribed coins original
```

### 5. 1.1.1.13.7.22 · PanelBudget

Risk **med**. ReaderInputs.bounds, via GridBounds budget is the consumer. Base 01f2b8d812. Probe PanelBudgetReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use the opens of ReaderLiveFees2752. Include the idle case and keep the externally supplied total.

```lean
theorem Ready2752.PanelBudget.checked
  (n : ℕ) (kind : ℕ → Option LiveKind)
    (paid : ℕ → ℚ) (fee : ℚ)
    (active : ∀ i < n, ∀ k, kind i = some k →
      (actionTable2752 k.row).fee ≤ paid i)
    (idle : ∀ i < n, kind i = none → 0 ≤ paid i)
    (total : (∑ i ∈ range n, paid i) ≤ fee) :
    Short2755.Windows.floorQ * liveJ kind n + liveH0 kind n +
      readerGamma' * liveZ kind n + liveHu kind n +
      Short2755.Windows.floorQ * liveStar kind n ≤ fee
```

### 6. 1.1.1.5.8.5 · VisitSeparate

Risk **low**. UpperFacts for ft/fs/fb, via SeparateVisits is the consumer. Base a4561e219 (astra-w17-reader-calls, imports R3uCalls2752). Probe VisitSeparateReady2752. The paper is on main at 359600d3fd. [VisitSelector2752.md](VisitSelector2752.md)

Preceding binder from the note: {D : Finset Query} (C : Calls D).

```lean
theorem Ready2752.VisitSeparate.checked:
    SeparateVisits C ↔
      (∀ d t c v, paidVisit (D := D) (0,0,0,d) .ht2 t c v →
        ((C.ht2 d).successes t c).select v = none) ∧
      (∀ s t c v, paidVisit (D := D) (0,0,s) .ht1 t c v →
        ((C.ht1 s).successes t c).select v = none) ∧
      (∀ b t c v, paidVisit (D := D) (0,b) .ht0 t c v →
        ((C.ht0 b).successes t c).select v = none)
```

### 7. 1.1.1.5.8.6 · VisitCoverage

Risk **low**. UpperFacts for ft, via Paid.withZeros is the consumer. Base a4561e219 (astra-w17-reader-calls, imports R3uCalls2752). Probe VisitCoverageReady2752. The paper is on main at 359600d3fd. [VisitSelector2752.md](VisitSelector2752.md)

Preceding binders from the note: {J : Type} {l : ℕ} (a : Paid J l) (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop). Inline the selector equivalence proof, or use a private lemma in this file.

```lean
theorem Ready2752.VisitCoverage.checked:
    (∃ b : Paid J l, b.successes = a.successes ∧ b.zero = run) ↔
    ∀ t c v, run t c v → (a.successes t c).select v = none
```

### 8. 1.1.1.13.7.10 · DQHit

Risk **med**. ReaderGrid2752.installedPath2752_gates / hD0 is the consumer. Base 01f2b8d812. Probe DQHitReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use the namespace and explicit operand types of ReaderGrid2752. Copy the binders appearing in the indicated consumer field, specializing to one usable row. Use the same predicate in the indicator and sum.

```lean
theorem Ready2752.DQHit.checked
  (N : ℕ) :
  ind (∃ i < N, HitDQ Δ x t d Q zavail i) ≤ ∑ i ∈ Finset.range N, ind (HitDQ Δ x t d Q zavail i)
```

### 9. 1.1.1.13.7.11 · MidHit

Risk **med**. ReaderGrid2752.installedPath2752_gates / hM is the consumer. Base 01f2b8d812. Probe MidHitReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use the namespace and explicit operand types of ReaderGrid2752. Copy the binders appearing in the indicated consumer field, specializing to one usable row. Use the same predicate in the indicator and sum.

```lean
theorem Ready2752.MidHit.checked
  (N : ℕ) :
  ind (∃ i < N, HitMid Δ x t d M hid i) ≤ ∑ i ∈ Finset.range N, ind (HitMid Δ x t d M hid i)
```

### 10. 1.1.1.13.7.12 · UpHit

Risk **med**. ReaderGrid2752.installedPath2752_gates / hA is the consumer. Base 01f2b8d812. Probe UpHitReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use the namespace and explicit operand types of ReaderGrid2752. Copy the binders appearing in the indicated consumer field, specializing to one usable row. Use the same predicate in the indicator and sum.

```lean
theorem Ready2752.UpHit.checked
  (N : ℕ) :
  ind (∃ i < N, HitUp Δ x t d U i) ≤ ∑ i ∈ Finset.range N, ind (HitUp Δ x t d U i)
```

### 11. 1.1.1.13.7.4 · ChargeH0

Risk **med**. ReaderInputs.bounds / physical grid row charges is the consumer. Base 01f2b8d812. Probe ChargeH0Ready2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use ReaderLiveFees2752 and the usable-subtype equation in onUsable_spec. Keep the same kinds argument as the consumer.

```lean
theorem Ready2752.ChargeH0.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (kind : {r // Us r} → ℕ → Option LiveKind) (n : ℕ) (r : {r // Us r}) :
  (if h : Us r.val then liveH0 (kind ⟨r.val,h⟩) n else 0) = liveH0 (kind r) n
```

### 12. 1.1.1.13.7.5 · ChargeZ

Risk **med**. ReaderInputs.bounds / physical grid row charges is the consumer. Base 01f2b8d812. Probe ChargeZReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use ReaderLiveFees2752 and the usable-subtype equation in onUsable_spec. Keep the same kinds argument as the consumer.

```lean
theorem Ready2752.ChargeZ.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (kind : {r // Us r} → ℕ → Option LiveKind) (n : ℕ) (r : {r // Us r}) :
  (if h : Us r.val then liveZ (kind ⟨r.val,h⟩) n else 0) = liveZ (kind r) n
```

### 13. 1.1.1.13.7.6 · ChargeHu

Risk **med**. ReaderInputs.bounds / physical grid row charges is the consumer. Base 01f2b8d812. Probe ChargeHuReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use ReaderLiveFees2752 and the usable-subtype equation in onUsable_spec. Keep the same kinds argument as the consumer.

```lean
theorem Ready2752.ChargeHu.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (kind : {r // Us r} → ℕ → Option LiveKind) (n : ℕ) (r : {r // Us r}) :
  (if h : Us r.val then liveHu (kind ⟨r.val,h⟩) n else 0) = liveHu (kind r) n
```

### 14. 1.1.1.13.7.8 · ChargeStar

Risk **med**. ReaderInputs.bounds / physical grid row charges is the consumer. Base 01f2b8d812. Probe ChargeStarReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use ReaderLiveFees2752 and the usable-subtype equation in onUsable_spec. Keep the same kinds argument as the consumer.

```lean
theorem Ready2752.ChargeStar.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (kind : {r // Us r} → ℕ → Option LiveKind) (n : ℕ) (r : {r // Us r}) :
  (if h : Us r.val then liveStar (kind ⟨r.val,h⟩) n else 0) = liveStar (kind r) n
```

### 15. 1.1.1.13.7.13 · ChargeJ

Risk **med**. ReaderInputs.bounds / Jx charge hJ is the consumer. Base 01f2b8d812. Probe ChargeJReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

J is the suffix-state count on the original row. Extend its rational cast by zero as in the note.

```lean
theorem Ready2752.ChargeJ.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (J : {r // Us r} → ℕ) (r : {r // Us r}) :
  (J r : ℚ) ≤ (if h : Us r.val then (J ⟨r.val,h⟩ : ℚ) else 0)
```

### 16. 1.1.1.14.5.11.1 · MemberBackground

Risk **med**. GenuineSource.template / RawTable agreement is the consumer. Base 0254befc1 (astra-w22-nonce, imports ReaderInstalledSource2752). Probe MemberBackgroundReady2752. The paper is on main at 359600d3fd. [TransportedMember2752.md](TransportedMember2752.md)

Reproduce sourceWith from the note in a private definition. Use the preceding rows and tab binders.

```lean
theorem Ready2752.MemberBackground.checked
  (u : Member F T a D R) :
    (fun q : D => ((sourceWith rows tab).recordAt u).Δ.bg q.val) = tab u
```

### 17. 1.1.1.14.5.11.3 · MemberAttached

Risk **med**. Attached.full on the expanded template is the consumer. Base 0254befc1 (astra-w22-nonce, imports ReaderInstalledSource2752, ReaderInstalledExpanded2752). Probe MemberAttachedReady2752. The paper is on main at 359600d3fd. [TransportedMember2752.md](TransportedMember2752.md)

Reproduce sourceWith as a private definition. Copy the rows, tab, sites, finite R, n and back binders from the source section in the note.

```lean
theorem Ready2752.MemberAttached.checked
  (ω : {o // (((sourceWith rows tab).template sites).expanded n back).usable o})
    (i j : Half) :
    let P := (sourceWith rows tab).template sites
    let t := (P.link n).symm ω
    Attached (rows t.1).menu (rows t.1).seed (extend D ∅ (tab t.1)) (key i j)
      ((P.expanded n back).gate ω i j)
```

### 18. 1.1.1.14.5.11.2 · MemberSeed

Risk **med**. Attached.seed at the background replacement is the consumer. Base 0254befc1 (astra-w22-nonce, imports ReaderInstalledSource2752). Probe MemberSeedReady2752. The paper is on main at 359600d3fd. [TransportedMember2752.md](TransportedMember2752.md)

Reproduce sourceWith privately. Use the preceding rows, tab and sites binders.

```lean
theorem Ready2752.MemberSeed.checked
  (u : Member F T a D R) (i j : Half) :
    Attached (rows u).menu (rows u).seed (extend D ∅ (tab u)) (key i j)
      (((sourceWith rows tab).template sites).gate u i j)
```

### 19. 3.1.3.4 · SweepMasks

Risk **low**. sweepRetained, exact mask extraction is the consumer. Base d567274d44. Probe SweepMasksReady2752. The paper is on main at 359600d3fd. [RetainedRows2752.md](RetainedRows2752.md)

Use §2. Partition the finite sum into S and strict supersets. Keep the equality used by the exact-mask certificate. This is the local certificate rule, whose arithmetic premises remain explicit.

```lean
theorem Ready2752.SweepMasks.checked
  (I E : Finset (Fin 4) → ℕ)
  (check : ∀ S : Finset (Fin 4),
    I S = E S + ∑ R ∈ Finset.univ.filter (fun R => S ⊂ R), E R) :
  ∀ S : Finset (Fin 4), I S = ∑ R ∈ Finset.univ.filter (fun R => S ⊆ R), E R
```

### 20. 3.1.3.7 · SweepDirectedRound

Risk **low**. sweepRetained, directed backward-step certificate is the consumer. Base d567274d44. Probe SweepDirectedRoundReady2752. The paper is on main at 359600d3fd. [RetainedRows2752.md](RetainedRows2752.md)

Use §2 at both terminal and backward cells. This rule consumes the product inequalities checked for each cell and gives bounds on the rational quantity in units of 2^−176.

```lean
theorem Ready2752.SweepDirectedRound.checked
  {d z L U : ℕ} (den : 0 < d) (lo : d * L ≤ z) (hi : z ≤ d * U) :
  (L : ℚ) / 2^176 ≤ (z : ℚ) / ((d : ℚ) * 2^176) ∧
  (z : ℚ) / ((d : ℚ) * 2^176) ≤ (U : ℚ) / 2^176
```

### 21. 3.1.4.2 · Sweep16

Risk **low**. HeavyInputs.sweepRetained / sweepTicks is the consumer. Base d567274d44. Probe Sweep16Ready2752. The paper is on main at 359600d3fd. [RetainedRows2752.md](RetainedRows2752.md)

Use §§2 and 4 and scripts/Uniform2754WorkerThreeRetainedH12752.py (OLD, bits 112, grid 176). Define weightedUpper privately by replaying the eight brackets at k = 0, adding sweepCharge once and multiplying by W. The certificate has 23 live indices. Generate and check an arithmetic witness, including the initial binomial contraction. The link from that numerical upper to the physical probability is carbon work.

```lean
theorem Ready2752.Sweep16.checked :
  ∀ q : ℕ, 46 ≤ q → q < edgeCut (0 : Fin 3) →
  weightedUpper q ≤ (sweepTicks (0 : Fin 3) q : ℚ)
```

### 22. 3.1.4.3 · Sweep32

Risk **low**. HeavyInputs.sweepRetained / sweepTicks is the consumer. Base d567274d44. Probe Sweep32Ready2752. The paper is on main at 359600d3fd. [RetainedRows2752.md](RetainedRows2752.md)

Use §§2 and 4 and scripts/Uniform2754WorkerThreeRetainedH12752.py (OLD, bits 112, grid 176). Define weightedUpper privately by replaying the eight brackets at k = 1, adding sweepCharge once and multiplying by W. The certificate has 27 live indices. Generate and check an arithmetic witness, including the initial binomial contraction. The link from that numerical upper to the physical probability is carbon work.

```lean
theorem Ready2752.Sweep32.checked :
  ∀ q : ℕ, 46 ≤ q → q < edgeCut (1 : Fin 3) →
  weightedUpper q ≤ (sweepTicks (1 : Fin 3) q : ℚ)
```

### 23. 3.1.4.4 · Sweep64

Risk **low**. HeavyInputs.sweepRetained / sweepTicks is the consumer. Base d567274d44. Probe Sweep64Ready2752. The paper is on main at 359600d3fd. [RetainedRows2752.md](RetainedRows2752.md)

Use §§2 and 4 and scripts/Uniform2754WorkerThreeRetainedH12752.py (OLD, bits 112, grid 176). Define weightedUpper privately by replaying the eight brackets at k = 2, adding sweepCharge once and multiplying by W. The certificate has 28 live indices. Generate and check an arithmetic witness, including the initial binomial contraction. The link from that numerical upper to the physical probability is carbon work.

```lean
theorem Ready2752.Sweep64.checked :
  ∀ q : ℕ, 46 ≤ q → q < edgeCut (2 : Fin 3) →
  weightedUpper q ≤ (sweepTicks (2 : Fin 3) q : ℚ)
```

### 24. 3.2.4.2 · FirstOld35

Risk **low**. LargePort.firstCap / ExitChange bracket comparison is the consumer. Base d567274d44. Probe FirstOld35Ready2752. The paper is on main at 359600d3fd. [RetainedRows2752.md](RetainedRows2752.md)

Use §3, width 32 load 29, old tariff, lower (3,5] pass. Define quote privately by the two flag passes, the directed 200-bit bracket contractions, and the original bracket tariffs. Quote is in weighted ticks. The conclusion certifies the arithmetic side of the ExitChange comparison. Do not use the right-hand bound as the definition of quote.

```lean
theorem Ready2752.FirstOld35.checked :
  (4852425043877 : ℚ) / 10^6 ≤ quote
```

### 25. 3.2.4.3 · FirstNew34

Risk **low**. LargePort.firstCap / ExitChange bracket comparison is the consumer. Base d567274d44. Probe FirstNew34Ready2752. The paper is on main at 359600d3fd. [RetainedRows2752.md](RetainedRows2752.md)

Use §3, width 32 load 29, new (3,4] upper. Define quote privately by the two flag passes, the directed 200-bit bracket contractions, and the original bracket tariffs. Quote is in weighted ticks. The conclusion certifies the arithmetic side of the ExitChange comparison. Do not use the right-hand bound as the definition of quote.

```lean
theorem Ready2752.FirstNew34.checked :
  quote ≤ (2676529055882 : ℚ) / 10^6
```

### 26. 3.2.4.4 · FirstNew45

Risk **low**. LargePort.firstCap / ExitChange bracket comparison is the consumer. Base d567274d44. Probe FirstNew45Ready2752. The paper is on main at 359600d3fd. [RetainedRows2752.md](RetainedRows2752.md)

Use §3, width 32 load 29, new (4,5] upper. Define quote privately by the two flag passes, the directed 200-bit bracket contractions, and the original bracket tariffs. Quote is in weighted ticks. The conclusion certifies the arithmetic side of the ExitChange comparison. Do not use the right-hand bound as the definition of quote.

```lean
theorem Ready2752.FirstNew45.checked :
  quote ≤ (657643661256 : ℚ) / 10^6
```

### 27. 4.7.2.2 · BeforePool

Risk **high**. physical pre-exchange law PM is the consumer. Base 8410d0eee (astra-w22-nonce, imports Uniform2752NoncePoolReadout). Probe BeforePoolReady2752. The paper is on main at 359600d3fd. [BeforePool2752.md](BeforePool2752.md)

Use the opens of Uniform2752NoncePoolReadout. Obtain the permutation from Draw.free and use the inverse on both projections.

```lean
theorem Ready2752.BeforePool.checked
  {Ω V : Type} {n : ℕ} {D : Finset Query}
    {B : Draw Ω Empty V n D} {a : Adversary size}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D} {E : Type}
    (u : PoolReadout B a sites E) (i j : Half) (C : B.freeData i j) :
    ∃ p : Ω ≃ Pool a D E, ∀ w,
      B.before w i j =
        install (installationSeed (key i j)) D (sites (key i j))
          (p w).1.1 (p w).2.1 ∧
      B.coins w = privateTape a D E (p w)
```

### 28. 8.2.5.4.2.1 · SiblingSource

Risk **low**. Matches.siblings at the retained path is the consumer. Base fac7cb1e4 (astra-w21-measure, imports ReaderInstalledRoute2752, ReaderFieldsRetained2752). Probe SiblingSourceReady2752. The paper is on main at 359600d3fd. [ReadPathFields2752.md](ReadPathFields2752.md)

Use the note’s preceding binders {x : Paid} {d w z s i : MachineState}. Preserve the distinct earlier and observed states. Use retained-path projections directly from the base.

```lean
theorem Ready2752.SiblingSource.checked
  (r : Retained x d w z s i) (v : Values) :
    (∀ j, v.siblings.val j = HT3.value (sibling r j).1 (sibling r j).2) ↔
    ∀ j u, r.pr.earlier.Source x.rowIndex (observed (profile x.p) x.rowIndex s) j u →
      v.siblings.val j = HT3.value u.1 u.2
```

### 29. 8.2.5.4.2.2 · SiblingRetained

Risk **low**. Matches.siblings at the traced observation is the consumer. Base fac7cb1e4 (astra-w21-measure, imports ReaderInstalledRoute2752, ReaderFieldsRetained2752). Probe SiblingRetainedReady2752. The paper is on main at 359600d3fd. [ReadPathFields2752.md](ReadPathFields2752.md)

Use the note’s preceding binders {x : Paid} {d w z s i : MachineState}. Preserve the distinct earlier and observed states. Use retained-path projections directly from the base.

```lean
theorem Ready2752.SiblingRetained.checked
  (r : Retained x d w z s i) (v : Values) :
    (∀ j, v.siblings.val j = HT3.value (sibling r j).1 (sibling r j).2) ↔
    ∀ j, v.siblings.val j = r.o.val j
```

### 30. 8.2.5.4.2.3 · TipInputs

Risk **low**. Matches nonce and leaf projections is the consumer. Base fac7cb1e4 (astra-w21-measure, imports ReaderInstalledRoute2752, ReaderFieldsRetained2752). Probe TipInputsReady2752. The paper is on main at 359600d3fd. [ReadPathFields2752.md](ReadPathFields2752.md)

Use the note’s preceding binders {x : Paid} {d w z s i : MachineState}. Preserve the distinct earlier and observed states. Use retained-path projections directly from the base.

```lean
theorem Ready2752.TipInputs.checked
  (r : Retained x d w z s i) (v : Values) :
    ((∀ j, v.nonce j = r.reads.nonce j) ∧
      (∀ j, v.leaf j = r.reads.leaf j)) ↔
    ((∀ j, v.nonce j = (nonces r.pr j).toNat) ∧
      (∀ j, v.leaf j = labels r.pr j / newCT j.val))
```

## Carbon

The five tasks below are mathematical obligations. Each needs a paper
argument and review before Lean transcription. Choose one with primary
so the full proof and the numerical checks can proceed in parallel.

### 1. 1.1.1.11 · One tag law

```lean
  Z : Type
  [fZ : Fintype Z]
  T : Tags (RawTable × Experiment.Seed D) Z
  rep : T.Represents (avgKeys nu (Experiment.original D))
  hu : ∀ k, T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)
  full : ∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) → 0 < T.mass k → T.live k
```

ReaderMeasureProof2752 and TagReview2752 give the conditional argument. Keep the installed D, Ut, Us, Ub and Uo. Construct the actual representation and prove the support implications on both sides. Key-dependent predicates and zero-mass cases must agree on the same carrier.

### 2. 1.1.1.13 · Grid inequalities

```lean
  Ω : Type
  [fΩ : Fintype Ω]
  [nΩ : Nonempty Ω]
  Usable : Ω → Prop
  X : PairValues Ω
  fee : PairValues Ω
  η : Ω → Fin (2^128) → Fin (2^128) → Prop
  bounds : ∀ b₀, GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) T Q
    (slots T a Q panels b₀) hu Usable X fee η
```

The reader branch gives a conditional grid producer. Fill the unresolved comparisons on the installed physical population. The fee, support, hidden and available data must come from the same inverse member, with one fallback for all b₀. Use the sampler and installed-member premises in the census.

### 3. 1.1.1.14 · Transfer to the same score

```lean
  transfer : logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)
```

The installed transfer and the readout argument are available under coverage and exchange data. Construct those witnesses for the given a, Q and X. The inverse exchange must preserve table and coins jointly, including the fallback and rows outside usability. See ReadoutBefore2752 and PoolTransport2752.

### 4. 3.1 · Sweep retained

```lean
  sweepRetained : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 →
    W k (i+1) * (sweepCharge k (i+1) + prob (i+1) (fun a r =>
      Event.regular k a r ∧ sweepAllowed (MiddleBand.physical k (i+1)) a r)) ≤ sweepTicks k (i+1)
```

RetainedRows2752 and RetainedContact2752 identify the 78 live row caps. Relate the physical history measure to the eight disjoint exit brackets, with forced arrival, mask multiplicities and the charge included once. The missing proof must transport the bound across every live width and load.

### 5. 3.2 · First retained

```lean
  firstRetained : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    W k (i+1) * ((∑ j ∈ range 26, prob (i+1) (fun a r =>
      deepAt j k (i+1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i+1)) a r)) +
        spillS (Event.width k) (i+1)) ≤ firstPrice k (i+1)
```

RetainedRows2752 §3 and the split-row supplier on w11-physical-supplier at 2c1b0c3c05 price the early band. Realize the hypotheses on the actual selected history for all 51 rows. The q = 29, width-32 split changes one bracket. Combine its saving with the unchanged rows and keep spillS inside the weighted sum.

### Ownership and the bank premise

The joint domination work is assigned separately. In the enlarged log
domain of 1.1.1.3, Bank.book ⊆ D follows from log_book_sub and the union
inclusion. If an existing D is fixed by an installed supplier, proving
that it includes the bank and matches the consumers is a separate
compatibility obligation. Check which D the consumer supplies before
starting a new proof.
