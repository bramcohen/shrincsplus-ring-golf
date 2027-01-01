# Lean transcription and open mathematics at 2,752 bytes

Use [the census](StepCensus2752.md) and [the checklist](../CHECKLIST.md).
The final assembly signature is in Uniform2752FinalAssembly2752 on
int3-final-assembly at 01f2b8d812, based on the image-aligned port. It
groups 14 reader inputs, four low-bill inputs and four heavy-bill inputs.

## Neon

The 73 entries below have stage-4 arguments. The list starts with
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

### 1. 1.1.1.3 · LogDomain — claimed by opus-e1

Risk **med**. ReaderInputs.domain is the consumer. Base 01f2b8d812. Probe LogDomainReady2752. The paper is on main at 359600d3fd. [ReaderRowsLog2752.md](ReaderRowsLog2752.md)

Use §1. DHonest and DService are the finite sets supplied by the caller. The result is the domain inclusion for the explicit union.

```lean
theorem Ready2752.LogDomain.checked
  (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (DHonest DService : Finset ShrincsGolf.Query) :
  logDomain a ⊆ (logDomain a ∪ DHonest) ∪ DService
```

### 2. 1.1.1.12 · LogPanel — claimed by opus-e1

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

### 3. 1.1.1.14.3 · BeforeReadout — claimed by opus-e1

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

### 4. 1.1.1.14.5.6 · Prescribed — claimed by opus-e1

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

### 5. 1.1.1.13.7.22 · PanelBudget — claimed by opus-e1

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

### 6. 1.1.1.5.8.5 · VisitSeparate — claimed by opus-e1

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

### 7. 1.1.1.5.8.6 · VisitCoverage — claimed by opus-e1

Risk **low**. UpperFacts for ft, via Paid.withZeros is the consumer. Base a4561e219 (astra-w17-reader-calls, imports R3uCalls2752). Probe VisitCoverageReady2752. The paper is on main at 359600d3fd. [VisitSelector2752.md](VisitSelector2752.md)

Preceding binders from the note: {J : Type} {l : ℕ} (a : Paid J l) (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop). Inline the selector equivalence proof, or use a private lemma in this file.

```lean
theorem Ready2752.VisitCoverage.checked:
    (∃ b : Paid J l, b.successes = a.successes ∧ b.zero = run) ↔
    ∀ t c v, run t c v → (a.successes t c).select v = none
```

### 8. 1.1.1.13.7.10 · DQHit — claimed by opus-e1

Risk **med**. ReaderGrid2752.installedPath2752_gates / hD0 is the consumer. Base 01f2b8d812. Probe DQHitReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use the namespace and explicit operand types of ReaderGrid2752. Copy the binders appearing in the indicated consumer field, specializing to one usable row. Use the same predicate in the indicator and sum.

```lean
theorem Ready2752.DQHit.checked
  (N : ℕ) :
  ind (∃ i < N, HitDQ Δ x t d Q zavail i) ≤ ∑ i ∈ Finset.range N, ind (HitDQ Δ x t d Q zavail i)
```

### 9. 1.1.1.13.7.11 · MidHit — claimed by opus-e1

Risk **med**. ReaderGrid2752.installedPath2752_gates / hM is the consumer. Base 01f2b8d812. Probe MidHitReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use the namespace and explicit operand types of ReaderGrid2752. Copy the binders appearing in the indicated consumer field, specializing to one usable row. Use the same predicate in the indicator and sum.

```lean
theorem Ready2752.MidHit.checked
  (N : ℕ) :
  ind (∃ i < N, HitMid Δ x t d M hid i) ≤ ∑ i ∈ Finset.range N, ind (HitMid Δ x t d M hid i)
```

### 10. 1.1.1.13.7.12 · UpHit — claimed by opus-e1

Risk **med**. ReaderGrid2752.installedPath2752_gates / hA is the consumer. Base 01f2b8d812. Probe UpHitReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use the namespace and explicit operand types of ReaderGrid2752. Copy the binders appearing in the indicated consumer field, specializing to one usable row. Use the same predicate in the indicator and sum.

```lean
theorem Ready2752.UpHit.checked
  (N : ℕ) :
  ind (∃ i < N, HitUp Δ x t d U i) ≤ ∑ i ∈ Finset.range N, ind (HitUp Δ x t d U i)
```

### 11. 1.1.1.13.7.4 · ChargeH0 — claimed by opus-e1

Risk **med**. ReaderInputs.bounds / physical grid row charges is the consumer. Base 01f2b8d812. Probe ChargeH0Ready2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use ReaderLiveFees2752 and the usable-subtype equation in onUsable_spec. Keep the same kinds argument as the consumer.

```lean
theorem Ready2752.ChargeH0.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (kind : {r // Us r} → ℕ → Option LiveKind) (n : ℕ) (r : {r // Us r}) :
  (if h : Us r.val then liveH0 (kind ⟨r.val,h⟩) n else 0) = liveH0 (kind r) n
```

### 12. 1.1.1.13.7.5 · ChargeZ — claimed by opus-e1

Risk **med**. ReaderInputs.bounds / physical grid row charges is the consumer. Base 01f2b8d812. Probe ChargeZReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use ReaderLiveFees2752 and the usable-subtype equation in onUsable_spec. Keep the same kinds argument as the consumer.

```lean
theorem Ready2752.ChargeZ.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (kind : {r // Us r} → ℕ → Option LiveKind) (n : ℕ) (r : {r // Us r}) :
  (if h : Us r.val then liveZ (kind ⟨r.val,h⟩) n else 0) = liveZ (kind r) n
```

### 13. 1.1.1.13.7.6 · ChargeHu — claimed by opus-e1

Risk **med**. ReaderInputs.bounds / physical grid row charges is the consumer. Base 01f2b8d812. Probe ChargeHuReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use ReaderLiveFees2752 and the usable-subtype equation in onUsable_spec. Keep the same kinds argument as the consumer.

```lean
theorem Ready2752.ChargeHu.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (kind : {r // Us r} → ℕ → Option LiveKind) (n : ℕ) (r : {r // Us r}) :
  (if h : Us r.val then liveHu (kind ⟨r.val,h⟩) n else 0) = liveHu (kind r) n
```

### 14. 1.1.1.13.7.8 · ChargeStar — claimed by opus-e1

Risk **med**. ReaderInputs.bounds / physical grid row charges is the consumer. Base 01f2b8d812. Probe ChargeStarReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

Use ReaderLiveFees2752 and the usable-subtype equation in onUsable_spec. Keep the same kinds argument as the consumer.

```lean
theorem Ready2752.ChargeStar.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (kind : {r // Us r} → ℕ → Option LiveKind) (n : ℕ) (r : {r // Us r}) :
  (if h : Us r.val then liveStar (kind ⟨r.val,h⟩) n else 0) = liveStar (kind r) n
```

### 15. 1.1.1.13.7.13 · ChargeJ — claimed by opus-e1

Risk **med**. ReaderInputs.bounds / Jx charge hJ is the consumer. Base 01f2b8d812. Probe ChargeJReady2752. The paper is on main at 359600d3fd. [RowCharges2752.md](RowCharges2752.md)

J is the suffix-state count on the original row. Extend its rational cast by zero as in the note.

```lean
theorem Ready2752.ChargeJ.checked
  {Ω : Type} (Us : Ω → Prop) [DecidablePred Us]
  (J : {r // Us r} → ℕ) (r : {r // Us r}) :
  (J r : ℚ) ≤ (if h : Us r.val then (J ⟨r.val,h⟩ : ℚ) else 0)
```

### 16. 1.1.1.14.5.11.1 · MemberBackground — claimed by opus-e1

Risk **med**. GenuineSource.template / RawTable agreement is the consumer. Base 0254befc1 (astra-w22-nonce, imports ReaderInstalledSource2752). Probe MemberBackgroundReady2752. The paper is on main at 359600d3fd. [TransportedMember2752.md](TransportedMember2752.md)

Reproduce sourceWith from the note in a private definition. Use the preceding rows and tab binders.

```lean
theorem Ready2752.MemberBackground.checked
  (u : Member F T a D R) :
    (fun q : D => ((sourceWith rows tab).recordAt u).Δ.bg q.val) = tab u
```

### 17. 1.1.1.14.5.11.3 · MemberAttached — claimed by opus-e1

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

### 18. 1.1.1.14.5.11.2 · MemberSeed — claimed by opus-e1

Risk **med**. Attached.seed at the background replacement is the consumer. Base 0254befc1 (astra-w22-nonce, imports ReaderInstalledSource2752). Probe MemberSeedReady2752. The paper is on main at 359600d3fd. [TransportedMember2752.md](TransportedMember2752.md)

Reproduce sourceWith privately. Use the preceding rows, tab and sites binders.

```lean
theorem Ready2752.MemberSeed.checked
  (u : Member F T a D R) (i j : Half) :
    Attached (rows u).menu (rows u).seed (extend D ∅ (tab u)) (key i j)
      (((sourceWith rows tab).template sites).gate u i j)
```

### 19. 3.1.3.4 · SweepMasks — claimed by opus-e1

Risk **low**. sweepRetained, exact mask extraction is the consumer. Base d567274d44. Probe SweepMasksReady2752. The paper is on main at 359600d3fd. [RetainedRows2752.md](RetainedRows2752.md)

Use §2. Partition the finite sum into S and strict supersets. Keep the equality used by the exact-mask certificate. This is the local certificate rule, whose arithmetic premises remain explicit.

```lean
theorem Ready2752.SweepMasks.checked
  (I E : Finset (Fin 4) → ℕ)
  (check : ∀ S : Finset (Fin 4),
    I S = E S + ∑ R ∈ Finset.univ.filter (fun R => S ⊂ R), E R) :
  ∀ S : Finset (Fin 4), I S = ∑ R ∈ Finset.univ.filter (fun R => S ⊆ R), E R
```

### 20. 3.1.3.7 · SweepDirectedRound — claimed by opus-e1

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

## Additional transcription tasks

Opus-e1 claimed entries 1–20. Entries 31–60 use fresh files and can be taken independently. Where a proof uses a helper in another entry, its proof is local to the assigned file or taken from the pinned base.

### 31. 1.1.1.9 · InstalledRows — claimed by neon-1

Risk **med**. The consumer needs the comparison in census 1.1.1.9. Base 359600d3fd. Probe InstalledRowsReady2752. Paper on main at 1890d82ffb. [ReaderAssembly2752.md](ReaderAssembly2752.md)

Import Uniform2752SecurityImages2752 and the dependencies in the paper. Use its namespace and context for decision graph. Use the opens of the installed RowsPremise in Uniform2752SecurityImages2752. Use §3 and ReaderRowsPremiseAudit2752 at 94b221625. Install the four W predicates and avgKeys nu (Experiment.original D) in the decision graph. Construct the actual RowsPremise directly. Keep installation of the physical exposed record as its own premise in the subsequent consumer.

```lean
theorem Ready2752.InstalledRows.checked
  (D : Finset ShrincsGolf.Query)
  (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
  (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
  (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
  (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D)) :
  RowsPremise D Ut Us Ub Uo
```

### 32. 1.1.1.12.10 · BeforeTagFactor — claimed by neon-1

Risk **low**. The consumer needs the comparison in census 1.1.1.12.10. Base d567274d44. Probe BeforeTagFactorReady2752. Paper on main at 1890d82ffb. [TagPanels2752.md](TagPanels2752.md)

Import Uniform2752ReaderPanels and the dependencies in the paper. Use its namespace and context for beforeTag. Use the tag factorization in §1 before assigning the logged reader leaf. Preserve the explicit fallback on an empty fibre.

```lean
theorem Ready2752.BeforeTagFactor.checked
  {W B A : Type} (tag : W → Option B) (read : W → A)
    (fallback : B → A) :
    (∃ f : B → A, ∀ w b, tag w = some b → f b = read w) ↔
    ∀ u v b, tag u = some b → tag v = some b → read u = read v
```

### 33. 1.1.1.13.2.3 · IdleGrid — claimed by neon-1

Risk **low**. The consumer needs the comparison in census 1.1.1.13.2.3. Base 0254befc1. Probe IdleGridReady2752. Paper on main at 1890d82ffb. [FactoryRows2752.md](FactoryRows2752.md)

Import Uniform2752ReaderLogAssembly and the dependencies in the paper. Use its namespace and context for grid_change_idle. Take the opens and tag definitions in the paper. Transport the source inequality with all active observations fixed.

```lean
theorem Ready2752.IdleGrid.checked
  {K Z Ω : Type} [Fintype Z] [DecidableEq K]
    [Fintype Ω] [Nonempty Ω] (F : K → Failures) (T : Tags K Z)
    (Q : ℕ) (z z' : Option T.B → Slot (Q-2))
    (hu : ∀ k, T.live k → usable (F k)) (Us : Ω → Prop)
    (X fee : PairValues Ω) (η : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (same : ∀ b, z (some b) = z' (some b))
    (h : GridBounds F T Q z hu Us X fee η) :
    GridBounds F T Q z' hu Us X fee η
```

### 34. 1.1.1.13.2.2.5 · ActiveSuffixBill — claimed by neon-1

Risk **low**. The consumer needs the comparison in census 1.1.1.13.2.2.5. Base d567274d44. Probe ActiveSuffixBillReady2752. Paper on main at 1890d82ffb. [SuffixSource2752.md](SuffixSource2752.md)

Import Uniform2752ReaderBill and the dependencies in the paper. Use its namespace and context for ServiceTag.suffix_bill. Use the exact rational suffix sum on the active observation. Keep signal at the original core.

```lean
theorem Ready2752.ActiveSuffixBill.checked
  {q : ℕ} (s : ServiceTag q)
    (g : Game Answer) (u : ReaderAtom q) :
    castQ (s.rateSum g u + ind (s.marked g u)) ≤ s.bill g u
```

### 35. 1.1.1.13.2.2 · SuffixGridSource — claimed by neon-1

Risk **high**. The consumer needs the comparison in census 1.1.1.13.2.2. Base d567274d44. Probe SuffixGridSourceReady2752. Paper on main at 1890d82ffb. [SuffixSource2752.md](SuffixSource2752.md)

Import Uniform2752ReaderSource and the dependencies in the paper. Use its namespace and context for suffix_source. Use the section variables of Uniform2752ReaderSource from the note. Supply its local suffix bill argument directly using Uniform2752ReaderBill.

```lean
theorem Ready2752.SuffixGridSource.checked
  (ready : ∀ b, (z (some b)).service = some (service b) ∧ (service b).Calm)
    (count : ∀ b y,
      castQ ((((univ.filter fun i => tag i = some b).filter fun i => obs i = y).card : ℚ) /
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) ≤
      castQ (T.w b) * Pr[= y | atomLaw (Q-2) (gameAt F T Q z hu b) (optionsAt F T Q z b)]) :
    castQ (gridMean (fun ω a r =>
      sourceFee F T Q z hu tag obs service ω a r +
      ind (sourceMark F T Q z hu tag obs service ω a r))) ≤
      ∑ b, castQ (T.w b) * restAt F T Q z hu b
```

### 36. 1.1.1.13.4.8.1 · WriterScope — claimed by neon-1

Risk **low**. The consumer needs the comparison in census 1.1.1.13.4.8.1. Base 0254befc1. Probe WriterScopeReady2752. Paper on main at 1890d82ffb. [TrialScope2752.md](TrialScope2752.md)

Import ReaderInstalledRunGrid2752 and the dependencies in the paper. Use its namespace and context for scope_writer. Use the scope variables from the note and the same rawScope in agreement and restriction.

```lean
theorem Ready2752.WriterScope.checked
  (agree : ∀ q ∈ D, H q = w.h q)
    (sub : rawScope w.sk w.tree ⊆ D) (i : ℕ)
    (same : real programs w.sk H w.p w.tree i = Run w.p w.tree w.x i) :
    w.Agree i ∧
    (Diff programs w.sk H w.p w.tree w.x (Run w.p w.tree w.x i) ↔
     Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i))
```

### 37. 1.1.1.13.4.10 · LaunchScope — claimed by neon-1

Risk **med**. The consumer needs the comparison in census 1.1.1.13.4.10. Base 0254befc1. Probe LaunchScopeReady2752. Paper on main at 1890d82ffb. [TrialScope2752.md](TrialScope2752.md)

Import ReaderInstalledRunGrid2752 and the dependencies in the paper. Use its namespace and context for scope_launch. Use the original launch implication before rewriting the read-limited hash.

```lean
theorem Ready2752.LaunchScope.checked
  (agree : ∀ q ∈ D, H q = w.h q)
    (sub : rawScope w.sk w.tree ⊆ D) :
    ILaunch programs w.sk H w.p w.tree w.x w.N w.E w.Active w.Fits ↔
    ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits
```

### 38. 1.1.1.13.4 · ReachedWriter — claimed by neon-1

Risk **high**. The consumer needs the comparison in census 1.1.1.13.4. Base 40047e9e7. Probe ReachedWriterReady2752. Paper on main at 1890d82ffb. [TrajectoryReview2752.md](TrajectoryReview2752.md)

Import ReaderInstalledRunGrid2752 and the dependencies in the paper. Use its namespace and context for writer_of_next. Use the trial scope in the paper and derive the result from successor agreement at the same selected run.

```lean
theorem Ready2752.ReachedWriter.checked
  (ag : w.Agree u) (next : w.Agree (u+1)) :
    ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x u)
```

### 39. 1.1.1.13.4.8.4 · AgreeNext — claimed by neon-1

Risk **low**. The consumer needs the comparison in census 1.1.1.13.4.8.4. Base 0254befc1. Probe AgreeNextReady2752. Paper on main at 1890d82ffb. [SelectedWriter2752.md](SelectedWriter2752.md)

Import ReaderInstalledRunGrid2752 and the dependencies in the paper. Use its namespace and context for agree_step_iff. Copy the section variables of the note. Expand agreement at the successor at the same trial.

```lean
theorem Ready2752.AgreeNext.checked
  (i : ℕ) (ag : w.Agree i) :
    w.Agree (i+1) ↔
      ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i)
```

### 40. 1.1.1.13.4.8.5 · WriterGrid — claimed by neon-1

Risk **low**. The consumer needs the comparison in census 1.1.1.13.4.8.5. Base 0254befc1. Probe WriterGridReady2752. Paper on main at 1890d82ffb. [SelectedWriter2752.md](SelectedWriter2752.md)

Import ReaderInstalledRunGrid2752 and the dependencies in the paper. Use its namespace and context for writer_on_draw. Prove the needed scope and successor rewrites locally from the base definitions.

```lean
theorem Ready2752.WriterGrid.checked
  {Ω V : Type} {N : ℕ} {D : Finset Query}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (a s : Half)
    (onGrid : OnDraw w B ω a s)
    (advance : ∀ t < w.N, w.Agree t → w.Active t →
      IsSign w.p w.tree w.x t → w.Agree (t+1))
    (i : ℕ) (hi : i < N)
    (same : real programs (key a s) (B.oracle ω a s)
        (gridServiceP B.layer B.suffix ω) (B.tree ω) i =
      Run (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) i)
    (sign : IsSign (gridServiceP B.layer B.suffix ω)
      (B.tree ω) (B.labels ω) i) (active : w.Active i) :
    ¬ Diff programs (key a s) (B.oracle ω a s)
      (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω)
      (Run (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) i)
```

### 41. 1.1.1.13.5.7 · ReleaseJoint — claimed by neon-2

Risk **high**. The consumer needs the comparison in census 1.1.1.13.5.7. Base 0254befc1. Probe ReleaseJointReady2752. Paper on main at 1890d82ffb. [ReleaseChoice2752.md](ReleaseChoice2752.md)

Import ReaderPopulation2752 and the dependencies in the paper. Use its namespace and context for release_choose. Keep the successful verifier history and output row shared across the two implications.

```lean
theorem Ready2752.ReleaseJoint.checked
  {K : Type} (pg : Programs size) (sk : SecretKey)
    (h : Hash) (p : Service size (K × Coord)) (t : Raw size Bool)
    (x : K × Coord → Label) (N : Nat) (Kp Gen Fail E : Prop)
    (bad : Nat → Prop) (P : Point)
    (supply : Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
      (∀ i ≤ N, real pg sk h p t i = Run p t x i) → ¬ Fail → ¬ E →
      let es := (Run p t x N).1.2
      ∃ (xs : List Answer) (y : Answer) m pk (d : Decoded h m) need log g r T,
        Machine pg sk h m pk d es need log ∧
        Nonempty (Installed pg sk h m d es need P xs y E g r T)) :
    ∃ b : List Answer × Answer,
      StepsOff pg sk h p t x (fun _ => 1) Kp bad Gen False Fail False E
        P b.1 b.2 N ∧
      (Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
        (∀ i ≤ N, real pg sk h p t i = Run p t x i) →
        event P b.1 b.2 → E)
```

### 42. 1.1.1.13.7.20 · PaidMassAverage — claimed by neon-2

Risk **med**. The consumer needs the comparison in census 1.1.1.13.7.20. Base d567274d44. Probe PaidMassAverageReady2752. Paper on main at 1890d82ffb. [ProbeMass2752.md](ProbeMass2752.md)

Import Uniform2754TransportBottomDriverProbe and the dependencies in the paper. Use its namespace and context for mass_average. Use the cardinality bound for each projected pair and preserve multiplicity before averaging.

```lean
theorem Ready2752.PaidMassAverage.checked
  {D : Type} [Fintype D] [DecidableEq D]
    (E : D → Finset Label) (small : ∀ j, (E j).card ≤ 24)
    (p : (D → Label) → D → Label → ℚ)
    (pos : ∀ x ∈ box E, ∀ j a, 0 ≤ p x j a)
    (move : ∀ x ∈ box E, ∀ j u, u ∈ allowed E j →
      p x j (x j) ≤ p (Function.update x j u) j (x j)) :
    (∑ x ∈ box E, weight E x * ∑ j, p x j (x j)) ≤
      (∑ y ∈ box E, weight E y * ∑ j, ∑ a, p y j a) * ceiling
```

### 43. 1.1.1.13.3.8.10.1 · LocalOwnerReplace — claimed by neon-2

Risk **high**. The consumer needs the comparison in census 1.1.1.13.3.8.10.1. Base b4e60d4d9. Probe LocalOwnerReplaceReady2752. Paper on main at 1890d82ffb. [FocusedOwner2752.md](FocusedOwner2752.md)

Import ReaderMeasureOwnerNeed2752 and the dependencies in the paper. Use its namespace and context for local_replace. Use the exact installed D and the local record operands from the note. The condition localNeed delimits the reads to transport.

```lean
theorem Ready2752.LocalOwnerReplace.checked
  (x y : D → Ans)
    (agree : ∀ d, localNeed R E p s x d → x d = y d) :
    (first R (localHash E p x) s ↔ first R (localHash E p y) s) ∧
    localNeed R E p s x = localNeed R E p s y
```

### 44. 1.1.1.8.8.1 · OwnerOrder — claimed by neon-2

Risk **high**. The consumer needs the comparison in census 1.1.1.8.8.1. Base 230eb322a. Probe OwnerOrderReady2752. Paper on main at 1890d82ffb. [FocusedOrders2752.md](FocusedOrders2752.md)

Import SignLogOwnerFirstPass2752 and the dependencies in the paper. Use its namespace and context for return_of_order. Take the binders and opens in the statement block. Keep the ordered endpoint without requiring it to be a typed writer.

```lean
theorem Ready2752.OwnerOrder.checked
  {ι : Type} {h : Hash} {l : Tree}
    {c : Fin (newCT 0)} {f : ι → Ans} {xs : List ι} {s : MachineState}
    (I : MachineState → List ι → Prop)
    (step : ∀ v x ys, I v (x::ys) → pad v < 14 →
      (x::ys).length ≤ slots v → Wins c f (x::ys) v →
      ∃ u i, Prefix image h ownerStop v u i ∧
        pad u = pad v ∧ slots u = slots v ∧ Ready l u ∧
        (u.getMem 0x18f0).toNat = c.val ∧ h (query u) = f x ∧
        (status u (h (query u)) = 1 → ¬ Veto u) ∧
        ∀ t, Done l u t (h (query u)) → Resume l u t → I t ys)
    (init : I s xs) (small : pad s < 14)
    (size : xs.length ≤ slots s) (win : Wins c f xs s) :
    ∃ t n, Prefix image h ownerStop s t n ∧ Back l t 1
```

### 45. 1.1.1.8.8.4 · IsolatedRunning — claimed by neon-2

Risk **high**. The consumer needs the comparison in census 1.1.1.8.8.4. Base b60865b9f7. Probe IsolatedRunningReady2752. Paper on main at 1890d82ffb. [FocusedStart2752.md](FocusedStart2752.md)

Import SignLogCapChildInstalledStart2752 and the dependencies in the paper. Use its namespace and context for isolated_running. Use the Cap source and retain Installation and Choices at the same witness. See the note for the required entry equality.

```lean
theorem Ready2752.IsolatedRunning.checked
  {d : Height} {S b : MachineState}
    {g : Hash} {lists : Nat → List RowLabel} {v : Nat → Nat → RowLabel}
    (a : Alias29.U2752.SignerLog.Scan.TargetStages.SearchStart d S b)
    (inst : Alias29.U2752.LogCap.OwnerStart.Installation d b)
    (ok : Successful d g b (b.getMem 4320) lists v)
    (choices : Signer.OwnerMenu.Choices b)
    (l : OwnerOffer.Tree) (p : Place) :
    OwnerState d g l p lists v 0 b (initial d.value.toNat).phi
```

### 46. 3.1.1.5.1 · BracketEight

Risk **low**. The consumer needs the comparison in census 3.1.1.5.1. Base af03faba05. Probe BracketEightReady2752. Paper on main at 1890d82ffb. [SweepEight2752.md](SweepEight2752.md)

Import Uniform2752LargeSweepSchedule and the dependencies in the paper. Use its namespace and context for bracket8. Use the eight original endpoint brackets and their predecessor computation.

```lean
theorem Ready2752.BracketEight.checked
  {e m : ℕ} (he : e ∈ MiddleBand.endpoints true false) :
    MiddleBand.bracket (MiddleBand.endpoints true false) m e ↔
      m ≤ e ∧ (e = 1 ∨ pred8 e < m)
```

### 47. 3.1.1.5.3 · PeakEight

Risk **med**. The consumer needs the comparison in census 3.1.1.5.3. Base af03faba05. Probe PeakEightReady2752. Paper on main at 1890d82ffb. [SweepEight2752.md](SweepEight2752.md)

Import Uniform2752LargeSweepSchedule and the dependencies in the paper. Use its namespace and context for peak8. Derive the bracket rewrite locally from the enumerated endpoints. Keep the original acceptance cap.

```lean
theorem Ready2752.PeakEight.checked
  {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    {e : ℕ} (he : e ∈ MiddleBand.endpoints true false) :
    MiddleBand.atPeak k true false e a r ↔
      MiddleBand.sweepAllowed (MiddleBand.physical k q) a r ∧
      accepts (pred8 e) e (decide (e = 1)) (encode k a r).2
```

### 48. 3.1.1.5.4 · PriceEight

Risk **med**. The consumer needs the comparison in census 3.1.1.5.4. Base af03faba05. Probe PriceEightReady2752. Paper on main at 1890d82ffb. [SweepEight2752.md](SweepEight2752.md)

Import Uniform2752LargeSweepSchedule and the dependencies in the paper. Use its namespace and context for sweep8. Use the bracket and peak equations directly from the paper in this file. Leave the cap hypothesis on the same schedule.

```lean
theorem Ready2752.PriceEight.checked
  (k : Fin 3) (q : ℕ) (s : Schedule)
    (cap : ∀ e ∈ MiddleBand.endpoints true false, ∀ h : History,
      accepts (pred8 e) e (decide (e = 1)) h.2 →
      prob q (fun a r =>
        (Event.regular k a r ∧ MiddleBand.atPeak k true false e a r) ∧
          encode k a r = h) ≤
        startMass k q h.1 * productMass (s.terminal e) (s.block e) h.1 h.2)
    (budget : W k q * (MiddleBand.sweepCharge k q +
      ∑ e ∈ MiddleBand.endpoints true false, s.directed8 k q e) ≤ sweepTicks k q) :
    W k q * (MiddleBand.sweepCharge k q + prob q (fun a r =>
      Event.regular k a r ∧ MiddleBand.sweepAllowed (MiddleBand.physical k q) a r))
      ≤ sweepTicks k q
```

### 49. 3.2.3.1 · RetainedFront612

Risk **med**. The consumer needs the comparison in census 3.2.3.1. Base 33f612f59a. Probe RetainedFront612Ready2752. Paper on main at 1890d82ffb. [RetainedFrontSieve2752.md](RetainedFrontSieve2752.md)

Import Uniform2752InteriorBandSieveUpperRef and the dependencies in the paper. Use its namespace and context for front_le. Use the 612 endpoint/date/flag obligations. Reproduce frontNumerator as specified, using the named upperRef operand and without substituting any capped value beforehand.

```lean
theorem Ready2752.RetainedFront612.checked
  (e j : Nat) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29)) (hj : j < 36)
    (hb : FirstCover.supported 1 j b) (d : Fin 7) :
    frontNumerator (Retained.Recorded.firstRate e j b) j b d.val ≤
      (Retained.Recorded.price e j b).front d := sorry
```

### 50. 9.1.1 · GateFamilies — claimed by neon-3

Risk **high**. The consumer needs the comparison in census 9.1.1. Base 54313f539. Probe GateFamiliesReady2752. Paper on main at 1890d82ffb. [CommonGate2752.md](CommonGate2752.md)

Import ReaderMeasureGate2752 and the dependencies in the paper. Use its namespace and context for same_families. Use the installed exterior and section variables from ReaderMeasureSchedule2752.

```lean
theorem Ready2752.GateFamilies.checked
  (ω : m.Grid n) (a s : Fin (2^128)) :
    (m.gates n ω a s).fams = (m.data ω.1).fs (m.opening ω.1)
```

### 51. 9.1.2 · GateColumns — claimed by neon-3

Risk **high**. The consumer needs the comparison in census 9.1.2. Base 54313f539. Probe GateColumnsReady2752. Paper on main at 1890d82ffb. [CommonGate2752.md](CommonGate2752.md)

Import ReaderMeasureGate2752 and the dependencies in the paper. Use its namespace and context for same_columns. Use the projections of m.gates at the same exterior and prove the family equality locally.

```lean
theorem Ready2752.GateColumns.checked
  (ω : m.Grid n) (a s b t : Fin (2^128)) :
    (m.gates n ω a s).Δ = (m.gates n ω b t).Δ ∧
    (m.gates n ω a s).fams = (m.gates n ω b t).fams ∧
    (m.gates n ω a s).bg = (m.gates n ω b t).bg
```

### 52. 9.2.3 · PrescribedWords — claimed by neon-3

Risk **high**. The consumer needs the comparison in census 9.2.3. Base 54313f539. Probe PrescribedWordsReady2752. Paper on main at 1890d82ffb. [CommonGate2752.md](CommonGate2752.md)

Import ReaderMeasureGate2752 and the dependencies in the paper. Use its namespace and context for same_prescribed. Use the two TableWord projections at the same prescribed cell of the common family, with the common-family rewrite local to this module.

```lean
theorem Ready2752.PrescribedWords.checked
  (ω : m.Grid n) (a s b t : Fin (2^128)) :
    let F := (m.data ω.1).fs (m.opening ω.1)
    ∀ q c, gateAt F q = some c → (F c.1).Presc c.2 →
      (m.gates n ω a s).T q = (m.gates n ω b t).T q
```

### 53. 9.2.1 · SharedReindex — claimed by neon-3

Risk **high**. The consumer needs the comparison in census 9.2.1. Base 8410d0eee. Probe SharedReindexReady2752. Paper on main at 1890d82ffb. [SharedBuilder2752.md](SharedBuilder2752.md)

Import SignLogA5Triples2752 and the dependencies in the paper. Use its namespace and context for Shared.reindex. Use the builder opens in the paper. The leaf equations are explicit parameters and refer to the original numbering.

```lean
theorem Ready2752.SharedReindex.checked
  {l : Layer} {I J : Inputs}
    {t v : MachineState} (left : Shared l I t) (right : Shared l J v)
    (tree : t.getMem 0xb2008 = v.getMem 0xb2008)
    (cells : ∀ f, f < leaves l → ∀ k, k < 9 →
      t.getMem (source f k) = v.getMem (source f k)) :
    ∀ w : MachineState, Shared l J w ↔ Shared l I w
```

### 54. 9.4.1 · SelectedDigest — claimed by neon-3

Risk **high**. The consumer needs the comparison in census 9.4.1. Base ba6f06536. Probe SelectedDigestReady2752. Paper on main at 1890d82ffb. [SelectedResidue2752.md](SelectedResidue2752.md)

Import ReaderInstalledSelectedResult2752 and the dependencies in the paper. Use its namespace and context for selectedResidue. Use the selected-result opens. Keep one query list per pair of base and chosen runs.

```lean
theorem Ready2752.SelectedDigest.checked
  (bx : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (cx : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs)
    (by' : Selected y.h y.v l (input y l) (baseAt y.p l) (baseAt y.p l) c e rs)
    (cy : Selected y.h y.v l (input y l) (chosenAt y.p l) y.p v f rs) :
    (result x l).2 = (result y l).2 ↔
      Lower.label (lower l) (row x.p l) d t % Lower.divisor (lower l) =
      Lower.label (lower l) (row y.p l) f v % Lower.divisor (lower l)
```

### 55. 9.4.2.2 · SelectedWords — claimed by neon-3

Risk **low**. The consumer needs the comparison in census 9.4.2.2. Base ba6f06536. Probe SelectedWordsReady2752. Paper on main at 1890d82ffb. [SelectedResidue2752.md](SelectedResidue2752.md)

Import ReaderInstalledSelectedResult2752 and the dependencies in the paper. Use its namespace and context for selectedWords. Prove the selection equality locally if needed. Compare the actual selected traces, with their two lists kept distinct.

```lean
theorem Ready2752.SelectedWords.checked
  (bx : Selected x.h x.v l (input x l) (baseAt x.p l) (baseAt x.p l) b a qs)
    (cx : Selected x.h x.v l (input x l) (chosenAt x.p l) x.p t d qs)
    (by' : Selected y.h y.v l (input y l) (baseAt y.p l) (baseAt y.p l) c e rs)
    (cy : Selected y.h y.v l (input y l) (chosenAt y.p l) y.p v f rs)
    (lo : t.getMem (Lower.sibling (lower l) (row x.p l) 0 d) =
          v.getMem (Lower.sibling (lower l) (row y.p l) 0 f))
    (hi : t.getMem (Lower.sibling (lower l) (row x.p l) 0 d + 8) =
          v.getMem (Lower.sibling (lower l) (row y.p l) 0 f + 8)) :
    (result x l).2 = (result y l).2
```

### 56. 1.1.1.13.4.6.1 · GridTrialScore — claimed by neon-2

Risk **high**. The consumer needs the comparison in census 1.1.1.13.4.6.1. Base 0254befc1. Probe GridTrialScoreReady2752. Paper on main at 1890d82ffb. [RowExchange2752.md](RowExchange2752.md)

Import ReaderInstalledRunGrid2752 and the dependencies in the paper. Use its namespace and context for trial_score. Use the original draw, table, usable test and fallback in every projection of trial. The statement includes the fallback rows.

```lean
theorem Ready2752.GridTrialScore.checked
  (z : Ω × Half × Half) :
    (trial a Q B inside pk kept z).X = B.score a Q z.1 z.2.1 z.2.2
```

### 57. 9.3.3 · RelatedObserved — claimed by neon-3

Risk **low**. The consumer needs the comparison in census 9.3.3. Base 54313f539. Probe RelatedObservedReady2752. Paper on main at 1890d82ffb. [TicketPaths2752.md](TicketPaths2752.md)

Import SignPathPointers and the dependencies in the paper. Use its namespace and context for related_observed. Use SignPathCursor and SignPathPointers from the pinned base. Keep the two observations on their own states.

```lean
theorem Ready2752.RelatedObserved.checked
  (k : Fin 4) (r : Nat) (s t : MachineState)
    (R : Nat → Word → Word → Prop)
    (first : R (top (owner k)) (s.getReg .x17) (t.getReg .x17))
    (second : R (top (owner k)) (s.getReg .x18) (t.getReg .x18))
    (down : ∀ j < top (owner k), ∀ a b, R (j+1) a b →
      R j (children s a).1 (children t b).1 ∧
      R j (children s a).2 (children t b).2) :
    ∀ j ≤ top (owner k),
      R j (chosen r j (observed k r s)) (chosen r j (observed k r t)) ∧
      R j (sibling r j (observed k r s)) (sibling r j (observed k r t))
```

### 58. 9.4.3 · MixedControls — claimed by neon-3

Risk **high**. The consumer needs the comparison in census 9.4.3. Base 2198dedaa. Probe MixedControlsReady2752. Paper on main at 1890d82ffb. [MixedControl2752.md](MixedControl2752.md)

Import ReaderPhysicalReturn2752 and the dependencies in the paper. Use its namespace and context for Vectors.controlMixed. Use Count with the opens at Vectors.controlOfTraces. Retain the mixed model suffixes and their original hashes.

```lean
theorem Ready2752.MixedControls.checked
  {p : P} {a b : Reading p}
    {i j start : MachineState} {n m : ℕ} {H G : Hash} {xs ys : List Query}
    (left : a.2.2.Realized a.1 a.2.1) (right : b.2.2.Realized b.1 b.2.1)
    (l : a.2.2.Returns i) (r : b.2.2.Returns j)
    (ti : Typed i) (tj : Typed j)
    (u : Prefix image H ownerStop start i n)
    (v : Prefix image G ownerStop start j m)
    (tu : TracePrefix H ownerStop start i n xs)
    (tv : TracePrefix G ownerStop start j m ys)
    (agree : ∀ q ∈ xs, q ∈ ys → H q = G q) :
    n = m ∧ Vectors.SameControl a b
```

### 59. 9.4.3.2 · InstalledControls — claimed by neon-3

Risk **high**. The consumer needs the comparison in census 9.4.3.2. Base 2198dedaa. Probe InstalledControlsReady2752. Paper on main at 1890d82ffb. [MixedControl2752.md](MixedControl2752.md)

Import ReaderPhysicalReturn2752 and the dependencies in the paper. Use its namespace and context for Vectors.controlInstalled. Use the installed version of the two traces. Use typedUnique directly on the same reference hash.

```lean
theorem Ready2752.InstalledControls.checked
  {p : P} {a b : Reading p}
    {i j start : MachineState} {n m : ℕ} {H : Hash}
    (left : a.2.2.Realized a.1 a.2.1) (right : b.2.2.Realized b.1 b.2.1)
    (l : a.2.2.Returns i) (r : b.2.2.Returns j)
    (ti : Typed i) (tj : Typed j)
    (u : Prefix image H ownerStop start i n)
    (v : Prefix image H ownerStop start j m) :
    n = m ∧ Vectors.SameControl a b
```

### 60. 8.2.5 · IssuedLocality — claimed by neon-3

Risk **low**. The consumer needs the comparison in census 8.2.5. Base 122f4b7af. Probe IssuedLocalityReady2752. Paper on main at 1890d82ffb. [IssuedStage2752.md](IssuedStage2752.md)

Import ReaderInstalledCatalog2752 and the dependencies in the paper. Use its namespace and context for issued_locality. Use the Routed opens in the note. The finite witness keeps every chosen catalog entry at the actual issued key and permits changes outside it.

```lean
theorem Ready2752.IssuedLocality.checked
  {w : Trial Empty} {m : Message}
    {pair : Node × Node} {U₀ : Loc → Lab} {get : Catalog}
    (scan : evalWithAnswerFn w.h (Top.root Top.scanFull w.sk) = some pair)
    (g : Genuine w.h w.sk U₀) (hit : OnIssued w m get) :
    ∃ K : Set (Uniform2752.Digest.Place × TicketRow.Key),
      (∀ p k, (p,k) ∈ K → w.kept p ∧ (∃ q, get p k = some q) ∧
        ∃ z, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z ∧
          w.kept (w.place m z) ∧ issuedKey w m z = k) ∧
      ∀ get' : Catalog, (∀ p k, (p,k) ∈ K → get' p k = get p k) →
        OutputRows w (table pair w.kept (assemble U₀ (supply get'))) m
```

### Entries 61 to 73

These take stage-4 census rows with no Lean whose papers state targets
not covered by entries 1 to 60. Each base is the commit where the stated
definitions are found. The names were checked against that base and its
imports, but the statements have not been elaborated. If a statement fails
to elaborate as written, report the mismatch to primary instead of changing
the type. Entry 67 shares row 9.1.1 with entry 50 but states a different
fact. No entry imports another probe.

### 61. 1.1.1.6.8.5 · VisitsNone — claimed by neon-2

Risk **low**. SeparateVisits.calls for the three rows (also 1.1.1.7.8.5) is the consumer. Base a4561e219 (astra-w17-reader-calls, imports R3uCalls2752, R3uVisits2752). Probe VisitsNoneReady2752. The paper is on main at 1890d82ffb. [VisitSelector2752.md](VisitSelector2752.md)

Use the namespace and opens of R3uCalls2752 with the note’s variable {D} (C : Calls D). Apply the selector equivalence pointwise to the top, suffix and branch fields. A private copy of separate_iff_none is allowed.

```lean
theorem Ready2752.VisitsNone.checked
  {D : Finset Query} (C : Calls D) :
    SeparateVisits C ↔
      (∀ d t c v, paidVisit (D := D) (0,0,0,d) .ht2 t c v →
        ((C.ht2 d).successes t c).select v = none) ∧
      (∀ s t c v, paidVisit (D := D) (0,0,s) .ht1 t c v →
        ((C.ht1 s).successes t c).select v = none) ∧
      (∀ b t c v, paidVisit (D := D) (0,b) .ht0 t c v →
        ((C.ht0 b).successes t c).select v = none)
```

### 62. 1.1.1.6.8.6 · ZeroFilter — claimed by neon-2

Risk **low**. Paid.recorded at the failure row is the consumer. Base a4561e219 (astra-w17-reader-calls, imports R3uCalls2752, R3uPhysical2752). Probe ZeroFilterReady2752. The paper is on main at 1890d82ffb. [VisitSelector2752.md](VisitSelector2752.md)

Use the namespace and opens of R3uCalls2752. At each argument the recorded zero is a.zero conjoined with run, so project the first conjunct one way and use funext and propext the other.

```lean
theorem Ready2752.ZeroFilter.checked
  {J : Type} {l : ℕ} (a : Paid J l)
    (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop) :
    (a.recorded run).zero = run ↔ ∀ t c v, run t c v → a.zero t c v
```

### 63. 1.1.1.13.4.2 · LaunchOnDraw — claimed by neon-2

Risk **med**. Trial.I on usable rows is the consumer. Base 0254befc1 (astra-w22-nonce, imports Uniform2752NonceScope, ReaderSupply2752, Uniform2752NonceDraw). Probe LaunchOnDrawReady2752. The paper is on main at 1890d82ffb. [TrialScope2752.md](TrialScope2752.md)

Use the namespace and opens of Uniform2752NonceScope with the variables {K : Type} (w : Trial K) {D : Finset Query} of entry 36. Rewrite the launch through the OnDraw fields, then use the scope comparison of entry 37, reproved privately instead of imported.

```lean
theorem Ready2752.LaunchOnDraw.checked
  {K : Type} (w : Trial K) {D : Finset Query} {Ω V : Type} {N : ℕ}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (a s : Half)
    (onGrid : OnDraw w B ω a s)
    (launch : ILaunch programs (key a s) (B.oracle ω a s)
      (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) N
      (gridIEP B.layer B.suffix B.tree B.labels B.gate ω a s)
      w.Active w.Fits) : w.I
```

### 64. 1.1.1.13.2.2.4 · SuffixIdleFee — claimed by neon-2

Risk **low**. The charge on tag none is the consumer. Base 01f2b8d812 (int3-final-assembly, imports Uniform2752ReaderBill, Uniform2752ReaderSource). Probe SuffixIdleFeeReady2752. The paper is on main at 1890d82ffb. [SuffixSource2752.md](SuffixSource2752.md)

Use the namespace, opens and section variables of Uniform2752ReaderSource, then the note’s variables tag, obs and service. Reproduce sourceFee and sourceMark from the note as private definitions. Reduce the match at h.

```lean
theorem Ready2752.SuffixIdleFee.checked
  (ω : Ω) (a r : Fin (2^128)) (h : tag (ω,a,r) = none) :
    sourceFee F T Q z hu tag obs service ω a r = 0
```

### 65. 1.1.1.13.1.7 · SuffixIdleMark — claimed by neon-2

Risk **med**. The mark η on tag none is the consumer. Base 01f2b8d812 (int3-final-assembly, imports Uniform2752ReaderBill, Uniform2752ReaderSource). Probe SuffixIdleMarkReady2752. The paper is on main at 1890d82ffb. [SuffixSource2752.md](SuffixSource2752.md)

Use the namespace, opens and section variables of Uniform2752ReaderSource, then the note’s variables tag, obs and service. Reproduce sourceFee and sourceMark from the note as private definitions. Reduce the match at h.

```lean
theorem Ready2752.SuffixIdleMark.checked
  (ω : Ω) (a r : Fin (2^128)) (h : tag (ω,a,r) = none) :
    ¬ sourceMark F T Q z hu tag obs service ω a r
```

### 66. 9.1 · RowColumns — claimed by neon-3

Risk **high**. The cross-secret gate at a fixed usable exterior is the consumer. Base db06cde4d (astra-w21-measure, imports ReaderMeasureMean2752). Probe RowColumnsReady2752. The paper is on main at 1890d82ffb. [RowGate2752.md](RowGate2752.md)

Use the namespace and opens of ReaderMeasureMean2752 inside Common, with the note’s variables {d : Draw} {V : Type} (m : Common d V) (n : ℕ). Unfold m.atCell. Only the key half depends on the column.

```lean
theorem Ready2752.RowColumns.checked
  {d : Draw} {V : Type} (m : Common d V) (n : ℕ)
    (ω : m.Rows n) (a s b t : Fin (2^128)) :
    (m.atCell n ω a s).Δ = (m.atCell n ω b t).Δ ∧
    (m.atCell n ω a s).fams = (m.atCell n ω b t).fams ∧
    (m.atCell n ω a s).bg = (m.atCell n ω b t).bg
```

### 67. 9.1.1 · UsableColumns — claimed by neon-3

Risk **high**. One Deep record per usable exterior before either key half is the consumer. Base db06cde4d (astra-w21-measure, imports ReaderMeasureMean2752). Probe UsableColumnsReady2752. The paper is on main at 1890d82ffb. [RowGate2752.md](RowGate2752.md)

Use the namespace and opens of ReaderMeasureMean2752 inside Common, with the note’s variables {d : Draw} {V : Type} (m : Common d V) (n : ℕ). The predicate Us plays no role beyond the subtype. Both equations hold by unfolding m.atCell and m.delta.

```lean
theorem Ready2752.UsableColumns.checked
  {d : Draw} {V : Type} (m : Common d V) (n : ℕ)
    (Us : m.Rows n → Prop) (ω : {r // Us r}) (a s : Fin (2^128)) :
    (m.atCell n ω.val a s).Δ = m.delta n ω.val ∧
    (m.atCell n ω.val a s).sk = key a s
```

### 68. 9.2.3.3 · RowFamilies — claimed by neon-3

Risk **high**. Both answers rewritten to the common family word is the consumer. Base db06cde4d (astra-w21-measure, imports ReaderMeasureMean2752). Probe RowFamiliesReady2752. The paper is on main at 1890d82ffb. [RowGate2752.md](RowGate2752.md)

Use the namespace and opens of ReaderMeasureMean2752 inside Common, with the note’s variables {d : Draw} {V : Type} (m : Common d V) (n : ℕ). Unfold m.atCell at the reference row ω.1.1.

```lean
theorem Ready2752.RowFamilies.checked
  {d : Draw} {V : Type} (m : Common d V) (n : ℕ)
    (ω : m.Rows n) (a s : Fin (2^128)) :
    (m.atCell n ω a s).fams = (m.data ω.1.1).fs (m.opening ω.1.1)
```

### 69. 9.2.2 · GateOther — claimed by neon-3

Risk **high**. gateOther identified extensionally off the execution path is the consumer. Base def48c692 (astra-w23-issued-import, imports Uniform2752CoupledGate). Probe GateOtherReady2752. The paper is on main at 1890d82ffb. [VisibleAnswer2752.md](VisibleAnswer2752.md)

Use the namespace and opens of Uniform2752CoupledGate with the note’s variables {sz : Sizes} {K : Type} {m : ℕ}. Substitute both equations. The statement compares the functions, not one value.

```lean
theorem Ready2752.GateOther.checked
  {sz : Sizes} {K : Type} {m : ℕ} {F G : Fin m → Family sz K}
    {b c : Query → BitVec 256} (fam : F = G) (bg : b = c) :
    gateOther F b = gateOther G c
```

### 70. 9.2.2.5.1 · AnswerForm — claimed by neon-3

Risk **low**. Direct reduction of UData.ans is the consumer. Base def48c692 (astra-w23-issued-import, imports Uniform2752CoupledGate, Uniform2752CoupledUpper). Probe AnswerFormReady2752. The paper is on main at 1890d82ffb. [VisibleAnswer2752.md](VisibleAnswer2752.md)

Use the namespace and opens of Uniform2752CoupledGate with the note’s variables {sz : Sizes} {K : Type} {m : ℕ}. Reproduce UData.showsWord from the note as a private definition. Split on the chain, availability and prescription tests.

```lean
theorem Ready2752.AnswerForm.checked
  {sz : Sizes} (U : UData sz) (es : History sz) (q : Query) :
    U.ans es q = if U.showsWord es q then some (U.W q) else none
```

### 71. 9.2.2.5 · AnswerEq — claimed by neon-3

Risk **high**. Both upper answers at one query across the grid is the consumer. Base def48c692 (astra-w23-issued-import, imports Uniform2752CoupledGate, Uniform2752CoupledUpper). Probe AnswerEqReady2752. The paper is on main at 1890d82ffb. [VisibleAnswer2752.md](VisibleAnswer2752.md)

Use the namespace and opens of Uniform2752CoupledGate with the note’s variables {sz : Sizes} {K : Type} {m : ℕ}. Reproduce UData.showsWord privately. Prove the answer form privately first, then compare two option values of the form if P then some w else none.

```lean
theorem Ready2752.AnswerEq.checked
  {sz : Sizes} (U V : UData sz) (es : History sz) (q : Query) :
    U.ans es q = V.ans es q ↔
      (U.showsWord es q ↔ V.showsWord es q) ∧
      (U.showsWord es q → U.W q = V.W q)
```

### 72. 9.2.3.1 · UpperCell — claimed by neon-3

Risk **high**. TableWord at a prescribed upper cell is the consumer. Base 1af747d8e (astra-w23-issued-import, imports ReaderInstalledSource2752, ReaderGateDisj2752). Probe UpperCellReady2752. The paper is on main at 1890d82ffb. [AttachedAnswer2752.md](AttachedAnswer2752.md)

Use the namespace and opens of ReaderInstalledSource2752 with the note’s variables {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h : Hash} {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}. Read both conjuncts from the upper field of the attachment at q.

```lean
theorem Ready2752.UpperCell.checked
  {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}
    (a : Attached d S h sk G) (q : Query)
    (hq : q ∈ (d.upper h).cells) :
    ((d.upper h).Presc q → G.T q = h q) ∧
    ∀ es v, G.Δ.other es q v = (d.upper h).ans es q
```

### 73. 9.2.2.5.3 · UpperPair — claimed by neon-3

Risk **high**. Upper answers of two attached gates with different secrets is the consumer. Base 1af747d8e (astra-w23-issued-import, imports ReaderInstalledSource2752, ReaderGateDisj2752). Probe UpperPairReady2752. The paper is on main at 1890d82ffb. [AttachedAnswer2752.md](AttachedAnswer2752.md)

Use the namespace and opens of ReaderInstalledSource2752 with the note’s variables {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h : Hash} {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}. Apply the cell statement to each attachment and compose. A private copy of UpperCell is allowed.

```lean
theorem Ready2752.UpperPair.checked
  {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}
    {sk' : SecretKey} {H : ReaderGateP CappedWriter.size Empty V}
    (a : Attached d S h sk G) (b : Attached d S h sk' H) (q : Query)
    (hq : q ∈ (d.upper h).cells) :
    ((d.upper h).Presc q → G.T q = H.T q) ∧
    ∀ es v w, G.Δ.other es q v = H.Δ.other es q w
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
