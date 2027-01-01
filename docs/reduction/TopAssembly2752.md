# Closing the capped 2752 security theorem

This is a source audit against main `4f6e8db2c` and the tips below.
The IDs follow [LeanRemaining](LeanRemaining2752.md) at `49ca37cfc`.
**Sol** means the stated application or transcription is sufficient once
its inputs exist. **Math** means a physical witness, compatibility proof
or invariant is still missing. Neither label asserts a build result.
Module names omit `.lean`. Branches below have the prefix `bramcohen/`.

## X. Final declaration and the image boundary

The following is the last step, after the suppliers below are closed.
Keep the imports and opens of SecurityClose2752, also importing
Uniform2752KeygenPrefix and the three closed suppliers. Rename the current
four-argument theorem to `images2752_security_of_inputs`. Lean cannot
overload this name with a new theorem by changing the number of premises.

```lean
namespace Alias29.U2752

theorem images2752_security : images2752.Security :=
  images2752_security_of_inputs reader2752 low2752 high2752 KeygenFloor.hkg

end Alias29.U2752
```

**Sol.** Equivalently use SecurityBands2752.images2752_security_of_bills
with just the first three arguments. The existing body already calls
`Narrow.security_images2752_rankStep` with the rank instance from
Uniform2752FinalPProductRankSlicesAll. G is exactly

    KeygenFloor.hkg : ∀ h sk, 380724 ≤ Alias29.Contest.calls h
      (Alias29.Contest.machinePrograms images2752 .keygen sk)

in Uniform2752KeygenPrefix. Neither key generation nor verification changes
at the switch. The reader is data in Type, so use a noncomputable definition
for its supplier. No variable, instance or placeholder may remain in X.

**T, Sol after merging the correct files.** Use `bramcohen/w2-a5-integrate`
`00eb9ae4b` (B) Images2752, SignLogCode2752 and SignLogImage2752 together.
The exact glue is `have same : images2752 = SignerLog.sub := SignerLog.sub_eq.symm`.
The code blob `b4e1506fb30` is the one in `w10-capsplit` `9c1dd1ff6`.
That commit alone still defines images2752 with Signer.image, as do
main and `bramcohen/opus-g1-sign-stack` `afd82582e` (G1). On those roots the
equality would give 7964 = 8006 by applying sign code length. Equal sizes
do not transport a signing experiment. The older failure log also has
8006 words, so length cannot identify the capped code.

B Images2752 and LegacyImages2752 both define legacy2752 and its projection
lemmas. W2 fixed this at `a9c66ed15` by keeping the legacy definition in
LegacyImages2752. Use this later revision. Keep the B SecurityClose2752 change passing
SignerLog.image to Verifier.LayerBudget.limits_proved. Recheck each old
Signer.image execution at the legacy root. SignLogTransport2752.steps
requires fetch agreement along the run and cannot transport through
the changed retry code without the new proof.

## M. Low bill

Open the namespaces of SecurityClose2752. Use these three closed inputs.
The result names in lowercase below are proposed glue names.

```lean
theorem low2752 : 10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  images2752_low_bill (F := 1136) (J := 4271/2) (L := 1144)
    retained2752 joint2752 lateSum2752 (by norm_num) le_rfl le_rfl
```

* **W, Sol.** Main Uniform2752RetainAssembly, in
  `Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752`
  under Reentry, gives
  `retainOfCommon rows terminal : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ 1136 + 123/1000`.
  Supply `rows : ∀ t : Fin 28, 3 ≤ t.val + 1 → commonPairRow t ≤ pairCap t`
  and `terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6`.
  These are Z and W3 in the inventory. The former needs the 26 individual
  comparisons, the latter the terminal walk receipts. Use the corrected
  ceiling and triangular support in [SourceReview](SourceReview2752.md).
  The large-load retained tables below bound a different expression.
* **J, Sol for the final combination.** On `bramcohen/astra-w17-history-lean`
  `fd8359741`, Uniform2752InteriorHistoryCertificate,
  `InteriorFold.Joint.History.joint_of_certificates families pays event cert wt total`
  gives `totalCost exactRows ≤ 4271/2`. Fix one kernel f, one
  `families : ∀ k q, Family k q` and one `cs : Fin 3 → ℕ → ℕ`.
  The following are the remaining exact inputs, with the same f in
  the certificate and charge. Use the case and program constructors
  of J1–J2 in the inventory. The history branch supplies
  `Certificate.bound`, `schedule_bound` in Uniform2752InteriorHistoryBridge
  and `positive_product` in Uniform2752InteriorHistoryProduct. It still
  needs concrete certificates and all 75 tick comparisons.

```lean
pays  : ∀ k q, (families k q).Pays
event : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
  interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
  (families k (i.val+1)).E a r
cert  : ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
  Nonempty (Certificate (families k q) c f)
wt    : PairBound f cs
total : tickSum cs ≤ 2220768243
```

* **L, Sol.** Uniform2752LatePort on main supplies
  `Ordinary2754.Triple.Repair.Lag.Physical.lateSum2752 : lateSum ≤ 1144`.
  Use the rational J conclusion above. The post-handoff ceiling 2233210306
  exceeds 2224520771 in `images2752_low_bill_of_ticks`. That route also
  asks for a smaller retained amount. No strengthening of J follows
  from changing units.

## H. Heavy bill

**Sol.** In Reentry.LargePort use Uniform2752LargeRetained on main.

```lean
theorem high2752 : 10^6 * largeBill coreHeavy ≤ 71358/100 :=
  heavy_of_retained sweep2752 first2752 middle2752 final2752
```

For each of these four declarations start with
`∀ k i, i ∈ range 98 → live k i →` and write q for i+1. The exact
conclusions, in order, are

```lean
46 ≤ q → W k q * (sweepCharge k q + prob q (fun a r =>
  Event.regular k a r ∧ sweepAllowed (MiddleBand.physical k q) a r)) ≤ sweepTicks k q
q < 46 → W k q * ((∑ j ∈ range 26, prob q (fun a r =>
  deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) +
  spillS (Event.width k) q) ≤ firstPrice k q
q < 46 → W k q * (∑ j ∈ Ico 26 36, prob q (fun a r =>
  deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) ≤ midPrice k q
q < 46 → ∀ j ∈ Ico 36 44, W k q * prob q (deepAt j k q) ≤ dateCap k q j
```

**Sol, finite row work still required.** H1 has 78 live sweep rows,
H2 and H2m have 51 live rows each, H3 has 408 unrestricted date cells.
See [HeavyReview](HeavyReview2752.md) and [RetainedContact](RetainedContact2752.md).
The supplier below only handles k = 1, i = 28 for H2 and H2m.
Use `subst k` and `subst i` on this branch and apply
`Recorded.first_bound_of_tables tables` and `Recorded.middle_bound_of_tables tables`
in Uniform2752RetainedWireBounds on `bramcohen/w11-physical-supplier` `2c1b0c3c0`.
In namespace LargePort.Retained.Recorded, open FirstCover.Tariff.Board.

```lean
theorem tables : Tables :=
  ⟨front2752,
   fun e j b he hj hb s hjs hs => selection_all e he j hj b hb s hjs hs,
   fun e j b he hj hb => transportSpec_all e he j hj b hb⟩
```

The two functions come from Uniform2752RetainedSelectionAll
(`bramcohen/opus-e1-selection` `e9265d769`) and Uniform2752RetainedTransportAll
(`bramcohen/opus-e1-transport` `1b6c24256`). The proof of endpoint membership
comes before j and the proof of j's bound before b. The missing front
is exactly

    ∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) →
      j < 36 → FirstCover.supported 1 j b → ∀ i : Fin 7,
      (upperRef 29 (firstRate e j b) (5-j) b Q29.K).getD i.val 0 ≤
        (price e j b).front i

**Sol.** Unfold frontCheck from Uniform2752LargeFirstReadWireConcrete.
For b = false, put r = firstRate e j false and z = i.val. Prove
`capsOf 29 Q29.K = caps29` and `r ∈ rates20` on the supported cases.
Use `sieve_le` and `rowB_eq` in Uniform2752RetainedFrontBound
(`bramcohen/opus-d1-front-sieve` `3ebc95883`) with first = min (5-j) 2.
The remaining finite inequality is
`(rowL r).getD (7 * min (5-j) 2 + z) 0 ≤ (price e j false).front i`.
For b = true use the three-entry branch of upperRef directly, with
the original 5-j, and zero past the end. A table lookup identity for
20 rates by itself supplies neither branch of frontCheck.

## R. The record actually consumed by the narrow proof

Work in Short2755.Primary.RootGame.Alias29.External.Strong2754P,
opening Uniform2752.Reuse.Mask and ReaderCharge.Log. The closed type is

```lean
noncomputable def reader2752 :
    ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Reader2752 a Q
```

**Sol.** Introduce a, Q, low, hi. The following application fixes the
order of the remaining arguments. Each lower-case input below must be
constructed under those four binders. Use main Uniform2752ReaderLogAssembly
and Uniform2752ReaderLogRecord.

```lean
let r := ReaderCharge.Log.physicalReader a Q D Ut Us Ub Uo
  low hi domain ft fs fb fo rows T rep hu full panels bounds transfer
exact r.ofRecord κ factors SignerLog.sub_eq.symm
```

Avoid B Uniform2752ReaderConvert.LogReader.toReader2752 in this graph.
Its record literal omits K, keyRec, Bx and recMap, and passes rows indexed
by raw table and key at a field indexed by K. The image switch solves
the equality premise only. Here is a field-by-field construction.

1. **R1a, Sol.** Set Dm to one finite D with
   `domain : logDomain a ⊆ D`. Before sampling, include
   `sites : ∀ sk j, request (σ sk) j ∈ D` and
   `covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
   OracleComp ShrincsGolf.World Bool) ⊆ D` as in retained_transfer.
   Include the physical and permutation domains used by the rows.
   Uniform2752ReaderLog supplies logDomain, log_book_sub, log_domain_sub.
   The domain conversion in ofRecord gives hDm for runDomain2752 a.
2. **R1b–R3, Math for the installed instance.** At D give the four
   constants Ut₀, Us₀, Ub₀, Uo₀ of Uniform2752ReaderRowsLog or supply
   the same row types indexed by a key record. LogRows needs its
   actual row data and enabled/off-support proofs. The exact input
   types to physicalReader are below. In particular ft through fo
   are universal, including tables of zero probability. Supply issue
   at all four levels using the same first-pass executions as A5r.
   A bounded run on one reference oracle does not give invariance
   when just the recorded coordinates agree.

```lean
Ut : RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D))
Us : RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D))
Ub : RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D))
Uo : RawTable → SecretKey → OwnerRow (layoutDeep D)
ft : ∀ ρ sk t x, UpperFacts (Ut ρ sk) t x 3
fs : ∀ ρ sk s x, UpperFacts (Us ρ sk) s x 2
fb : ∀ ρ sk b x, UpperFacts (Ub ρ sk) b x 1
fo : ∀ ρ sk p x, OwnerFacts (Uo ρ sk) p x
```

3. **R5, Sol.** For `rows : RowsPremise D Ut Us Ub Uo` use
   `B₀ = B = RawTable × Experiment.Seed D`, record and keep identity,
   bt, bs, bb, bo the respective W tests on the components. The
   four rec equivalences are Iff.rfl. Map z to (z,z) under
   `avgKeys nu (Experiment.original D)` for joint. The first marginal
   follows by map composition and rec_keep by support of map.
   Independently give `κ : SecretKey → K` and
   `factors : RowFactors (D := D) κ Ut Us Ub Uo`. For genuinely
   constant rows use K = Unit and Uniform2752ReaderRecord.fixedFactors.
   For key-dependent rows independent of ρ take K = SecretKey and both
   κ and rep identity. In either case the required equalities are
   `U = fun _ sk => U referenceTable (rep (κ sk))` for each U.
   Quantifying over all raw tables is essential. The record conversion
   sets Bx to FineRecord D K and recMap to fineMap D κ.
4. **R4 and R6, Sol after the physical tags.** Let
   `F := productFail (L2752 D) (W2752 Ut Us Ub Uo)`. Supply the
   following with finite Z. The same T must be used in the population
   proof and the comparison. Use Uniform2752ReaderLogPrice.panels for
   the physical leaf construction at I = Empty.

```lean
T : Tags (RawTable × Experiment.Seed D) Z
rep : T.Represents (avgKeys nu (Experiment.original D))
hu : ∀ k, T.live k → usable (F k)
full : ∀ k, usable (F k) → 0 < T.mass k → T.live k
panels : T.B → PhysicalTag SignerLog.sub.sizes I
```

5. **R7–R10.** Fix a finite nonempty Ω, Usable : Ω → Prop,
   X fee : PairValues Ω and η : Ω → Fin (2^128) → Fin (2^128) → Prop.
   The two remaining exact targets are

```lean
bounds : ∀ b₀, GridBounds F T Q (ReaderCharge.Log.slots T a Q panels b₀)
  hu Usable X fee η
transfer : logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)
```

   **Sol** for the outer applications. Introduce b₀ before invoking
   ReaderPopulation2752.gridBounds_of_gates_pop in
   Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed. Use
   `pg := machinePrograms SignerLog.sub`. Its count and source are
   exactly GridBounds.count and .source. Its .path uses the *population*
   inputs hI_pop and hL_pop with hKb. Do not replace these by a bound
   for each fixed exterior, which can already fix the tape.
   **Math** for the actual family
   `G : {ω // Usable ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V`,
   with hΔ, hk, hX, lastWriter, fits, hIL, so and signal at the
   identical gridDest. Here K denotes the gate parameter in that lemma.
   The signer call floor F in the inventory is still required at
   successful executions. The exact missing type is

    ∀ sk m h, (evalWithAnswerFn h (machinePrograms images2752 .sign (sk,m))).isSome = true →
      3217187 ≤ calls h (machinePrograms images2752 .sign (sk,m))

   **Sol** for the remaining fee and population sums of that lemma
   at these same coordinates. For transfer, apply
   `retained_transfer a Q D domain σ sites complete covers` then
   monotonicity with the still needed comparison
   `installed SignerLog.sub a Q D σ sites ≤ castQ (gridMean X)`.
   Establish it by the two installed marginals, using the very same
   X as bounds. No default b₀ may be selected in the statement of
   transfer. C below supplies complete.

6. **R11, Sol.** Uniform2752ReaderLogAssembly.preparedReader sets
   Msg = Message, C = Option T.B × Uniform2754.Compiler.Tape (Q-2)
   and infers fMsg, dMsg, fC. The coin is paired (T.xi k) (Q-2).
   With z the chosen slots, v and adv are the input and player at
   z i.1 with player tape i.2. The amount is
   `T.amount (fun k => usable (F k)) (tagValue F T Q z hu)`.
   prepared_comparison supplies cmp, grid_top supplies top.
   physicalReader obtains a default by active_exists, then uses
   bounds there. The four factor equalities rewrite W2752rec in cmp,
   and the submission equality transports top. This accounts for
   every field of Uniform2752SecurityImages2752.Reader2752.

## C. Discharge completeness inside transfer

Use `sub := SignerLog.sub` throughout. With the opens of
SignLogCapIssueStatement2752 and SignLogCapTail2752, the following
application avoids requiring a common key-generation budget across keys.

```lean
theorem complete2752 : SignerLog.sub.Completeness :=
  SignerLog.sub.completeness_of_lost_key_run capPlan.lost
    (2047 / 2^139) (1 / 2^395)
    KeygenTie.total_2752
    (SignerLog.CapIssue.verified issue2752
      (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).1
      (by decide +kernel))
    (fun sk => (LostBound.keygenTie_lost_bound sk).trans key_direct)
    (cap_tail_le stage2752 rows2752 cover2752)
    Submission.frames_only_budget.le
```

**Sol.** Main Uniform2754CompletenessLostKeyRun supplies the application.
Top2752KeygenTieFull.total_2752 has `∀ h sk, ∃ pk,
(evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk`.
Top2752LostBound.keygenTie_lost_bound gives 717 / 2^142 for each key.
The narrowed plan agrees with capPlan. Uniform2752KeyFailure.key_direct
weakens this to 2047 / 2^139. HonestPointwise.frames_only_budget includes
the factor 2^256 for the union over messages. With the smaller key bound
the sum is 725 / 2^142. The tail must hold for **each** sk and m.

### S11. All successful paths

**Math.** On `bramcohen/opus-h1-s11` `63a354e81`, SignLogCapIssueStatement2752
defines the exact missing `issue2752 : SignerLog.CapIssue.Statement`.

```lean
∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
  (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk →
  Issued.Signing sub wire h sk m (Issued.SplitSalt.ask m) (accepts h m pk) (2^25) 15
```

**Sol** for the consumer. Use SignIssueWire2752's Signer.IssueWire.wire,
accepts and verify. `CapIssue.verified` supplies verify_sign at C = 502029.
The counters here are absolute fuel and **15** paid slots. Preserve i and j
separately. A residual `26-(j+1)` at a lower Request in PaidRows does
not change the outer slots to 26.

**Math** for the actual seek invariant J in SignLogCapIssueTrace2752.
For each loop fix one successful halt T, terminal Q and callback O.
SignLogCapIssueSearchLoop2752.search_loop needs the following two
transitions and a terminal continuation.

```lean
seek : ∀ x, J x → Issued.Path h im False (fun y => y = T) x →
  ∃ v, Positive h im x v ∧ (Q v ∨ O v)
callback : ∀ v, O v → Issued.Path h im False (fun y => y = T) v →
  ∃ y, Issued.Path h im False (fun z => z = y) v ∧ (Q y ∨ J y)
fin : ∀ y, Q y → Issued.Path h im False (fun z => z = T) y →
  Issued.Path h im True P y
```

Instantiate owner_search in SignLogCapIssueOwnerLoop2752 with the
suspended frames, live root cursor, ports and owner data at the same
x. Positivity of seek is the termination argument. A FixedSegment
can close at a successful ECALL before its postcondition and cannot
replace this trace. At the packing state y the remaining **Math**
obligation for the actual selected signature is the conjunction

```lean
TypedSig y k sig ∧
y.getMem 0x70000 = BitVec.ofNat 64 (salt z h n).val ∧
y.getMem 0x70008 = BitVec.ofNat 64 ((salt z h n).val / 2^64) ∧
y.getMem 0x70010 = 0 ∧
(evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack sig))).output = some ()
```

**Sol** once supplied. SignLogCapIssueSelected2752.selected_result then
gives `Issued.Path h SignerLog.History.im True (HaltResult z h m pk n) y`.
It assumes the last conjunct. Using CapIssue.verified to prove it
would use issue2752 to prove itself. Carry the keygen premise and
actual top pair through the selected siblings and prove verifier
acceptance directly. Combine with refusal and retry paths before
abstracting h. Record the successful call floor on these same paths.

## A5. The moving-limit tail

In Uniform2752.GiveUp.Phys.LogCapTail, SignLogCapTail2752.cap_tail_le
has the exact conclusion

```lean
∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
  withRandomOracle (CostBound.joint (capPlan.lost sk) (sub.run .sign (sk,m)))] ≤
  (1 : ENNReal) / 2^395
```

Use B SignLogTarget2752, with visit and S from the same TargetStages.
The application in C requires these three declarations.

* **A5s, Sol.** `stage2752 : ∀ sk m, CapStageModel sub visit S sk m`.
  Apply CapStageModel.ofLocations with tailLoaded and guarded from
  SignLogTargetTail2752, `StageFlags (visit sk m) (S sk m)` and
  `∀ D : Finset Query, Covers D → StageLocations
  (initialState sub .sign (sk,m)) D (S sk m)`. This supplies loaded,
  compose, guarded and replay. The locations must work on every
  covering domain.
* **A5r, Math.** `rows2752 : ∀ sk m μ, HasCappedRows sub visit S sk m μ`.
  Introduce D and produce `∃ E : Finset Query, D ⊆ E ∧ Covers E ∧
  Nonempty (ActiveCappedRows sub visit S sk m μ E)`. Prove the
  single field first for every Active i j, ReadyCap environment, selected
  place and eligible k : Fin 4, and every repaint w on E. The exact
  target, with s the initial state, is

```lean
CappedFirstPass k.val (R E k.val p) (fun y =>
  failedAt s (S sk m) (remFuel i) x a p k ((placeSub (R E k.val p)).install
    (Refresh.paint (lockedRun s (C s E) (footPhys (C s E) (R E)) fs) x.1 w) y))
```

  Use ActiveCappedRows.ofReadyPhys only after proving the corresponding
  successor-indexed statement. A5r quantifies over arbitrary μ and
  replacement hashes. A5c uses the actual mark under one hash.
* **A5c, Sol conditional on boot and paid paths.**
  `cover2752 : ∀ sk m, CapActualCover sub visit sk m` is
  `fun sk m => (LogCap.BootProof.paths (top2752 sk m) (paid2752 sk m)).actualCover`.
  B SignLogIndexedBootPaths2752, SignLogIndexedBoot2752 and
  SignLogIndexedCover2752 already give this implication through
  BootPaths.stops. The index at stopped is 0, 0, [] and the conclusion
  is 1. Use this capped route. A Front for a fixed 26 retries in
  SignLogActualCover2752 does not supply this statement.

### Boot and the bank invariant

In LogCap.BootProof with sk, m fixed the two remaining targets are

```lean
top2752 sk m : ∀ (h : Hash) (p : Node × Node),
  evalWithAnswerFn h (root scanFull sk) = some p → ∃ tree, Returned sk m h p tree
paid2752 sk m : ∀ (h : Hash) (p : Node × Node) (tree : MachineState),
  evalWithAnswerFn h (root scanFull sk) = some p → Returned sk m h p tree →
  OwnerStartup sk m h → Started sk m h (evalWithAnswerFn h (startup sk m)) →
  PaidProgress (tailEntry sk m) tree h (mark p) (visit sk m)
```

**Math.** B SignLogIndexedBootProof2752.Returned requires pc = 0x1010,
nonzero x10, Chosen, chosenPair tree = p, zero LOG, preserved words
16 and 24, BootSpan, and an actual Prefix and TracePrefix from
Signer.Entry.treeState (tailEntry sk m) with the same n ≤ 4416094483,
all queries common. G1 HT3LaunchSigner2752.tree produces a
`Piece Signer.image h P s (380724 + b)` with a continuation. It does
not provide Returned on SignerLog.image. Transport the unchanged
windows, recover the two-pass equality and a trace on the capped code.
B reverted the old standalone HT3 launch imports at `2d4eab54b`.
Check the startup image, register values and returned tree together.

**Sol** for preservation once the physical walk is available. B
SignLogBootBanks2752.startupOfBuilt supplies StartupBanks.
SignLogWalkWrites2752.walk_all_writes (from `bramcohen/astra-w17-walk-writes-lean`
`bc52340f2`) carries WalkWrites into the WalkEnd postcondition.
Use it at the actual seek state w and the same tree. If the walk is
replayed separately, identify endpoints by a deterministic prefix
ending at the first return. A closed segment by itself provides no
such endpoint. In SignLogStartupBanks2752.firstFromSeek supply the
Windows, Loaded .sign at 0x1010 and 0x18d0, StartupBanks w,
WalkWrites w tree, save, token, counts, narrowing, resume, zero log,
upper bank, seed, stored root and pad facts. The result is

    ∃ z, SignerLog.Scan.ExitLink SignerLog.image h a z 33 ∧
      ScanB entry tree h mark [] 0 0 z ∧ LowerBank .ht0 z

Preserve the bank on *each* retry and handoff. ScanAt without the
bank cannot be strengthened by projection. Within
SignerLog.Scan.TargetStages.Retry.A5 the second independent **Math**
input to SignLogA5BootGoal2752 is

    returnedRootsGoal := ∀ sk m h roots tree,
      LogCap.BootProof.Returned sk m h roots tree → ∃ c, HT3.Opening.Roots tree c

Use `launchFromBoot (boundsFromReturned (boundsFromReturnedRoots pr))`
to get `∀ x : Paid, TopBank x.old → ∃ d w z c, Steps image x.t z c w ∧
z ≤ 5833 ∧ c ≤ 6058 ∧ Launch x d w`. If the top construction only
gives roots for its chosen tree, either prove uniqueness from Returned.trace
or thread those roots in the selected execution. An existential over a
chosen tree does not imply this universal statement.

### From paid paths to the paired search

**Sol** at the outer application. In B SignLogIndexedChoice2752 use
`SelectedPaths.paid paths front` at v = evalWithAnswerFn h (startup sk m).
The missing paths have type `SelectedPaths (tailEntry sk m) tree v h (mark p)`.
With entry and mark bound to those values the target unfolds to

```lean
∀ fs i j old, ScanAt entry tree h mark fs i j old → ∀ p t,
  selectPhys mark fs (answer entry h i) = some p → Paying old t i (answer entry h i) p →
  let T := (program v).S (saltAt entry h i) (answer entry h i)
  Reached h T p ∧ ∃ decoded w a b, ExitLink image h t w a ∧
    Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧
    ComparedVisit h w T p b ∧ a+b+5 ≤ 2839000000
```

**Math.** Supply reachability, successful execution, Agreement and
the failure counts for this *same* visit. If using ScanB to get TopBank,
strengthen the scan induction through the actual stopping proof and
specialize only at its initial state. Adding a premise to SelectedPaths
alone loses the application of SelectedPaths.paid.

**Sol** after record bounds. Use B SignLogLowerReturnResult2752
`lowerReturnsOfRecords (bounds : RecordBounds x.p l) : LowerReturns x d w l y u s`.
The exact residual lemma is `∀ p l, RecordBounds p l`, i.e. for fixed p, l

```lean
∀ (I : Inputs) (G : Heap) (t : MachineState),
  (∀ f, f < leaves l → ∀ k ∈ [2,5,8], (I.triple f k).toNat < 2) →
  Produced l I G → Won l I G t →
  ∃ pairs, Picked p l pairs t ∧
    (Lower.nonce t (Lower.chosen (lower l) (row p l) 0 pairs)).toNat <
      Wire.leafNonceR (wireIndex l) ∧
    Lower.label (lower l) (row p l) pairs t < 131 * 2^HeadTrail.width (wireIndex l) ∧
    PathWire.LowerSiblings p (lower l) pairs t
```

Transcribe the induction from SignLogA5RecordBounds2752.md on
`bramcohen/astra-w17-record-bounds` `b1b848036`. The return contract is

```lean
Launch x d w → Entry x d w l y u s → ∀ f : Hash, ∃ t i qs,
  Prefix image f (stop l) s t i ∧ i + Retry.allowance x.p l ≤ reportSteps l ∧
  Report retryExtra x.p l s t ∧ Preserved s t ∧ TopBank t ∧
  heapAllowed x.p l qs ∧ AlignedAt f x l y t qs
```

B SignLogLowerReturnBuild2752.Entry.commonBuild, SignLogLowerReturnSeek2752.commonSeek,
SignLogLowerReturnLane2752.SeekStop.realize, SignLogLowerReturnLoop2752.together,
SignLogLowerReturnEnd2752.SearchSpan.finish and SignLogLowerReturnResult2752.matchModels
share one trace. Retain HeapFrameRun.frame_prefix and step_frame in this chain.
Use the revised branch split in `bramcohen/astra-w18-step-lean` `dd59fc69c` for the
x4/x6 BEQ. A test exploring both continuations needs a bound on both.
In B SignLogA5Projected2752 apply `reportsAtHash out launch entry f` for
`Reports f x.v s l y x.p (baseAt x.p l) (chosenAt x.p l) (reportSteps l)`
at arbitrary f, and `LowerReturns.product out launch entry : ProductAt x l y s`
for x.h. Instantiating the latter first discards the required generality.

### Single execution for the resource proof

**Sol.** W2 merged `bramcohen/opus-c1-cost27` `e20ed1265` at `d66107f28`.
Keep the SignLogHeapInstallLinks2752 import in SignLogHeapFrames2752
to avoid the cycle through SignLogHeapLinks2752. Keep 2627 in
SignLogHeapCostBound2752, distinct from 2616 for the physical miss.
Use SignLogHeapInitialPrice2752.initial_search_room and the accounting
in SignLogOfferSlack2752.md (`bramcohen/astra-w18-offer-price` `39a6747b8`).
The initial allowance includes setup, initial potential and
62 times (credit + 1). The per-slot prices are 198 and 199.

For SignLogHeapRootSupply2752 use

```lean
result_root (fr : FramedRuns l (inputsOf l s) h) (fits : Fits l)
  (pc : s.pc = resumePC l) (env : Environment l s) (zero : pad s = 0) :
  ResultAt h p l s
```

Prove Fits for ht2 by unfolding Fits and using `decide +kernel`.
For SignLogHeapSearchOffer2752 the adapter goal is `∀ l I h, FramedRuns l I h`.
Introduce l I h H s at0 sh and destruct
`search_det_frame (books_true l) h at0 (L := ledger0) trivial sh`
as ⟨n,t,k,dn,mn,o,_,p,q,f,le⟩. Use n, t and
`((succ l I h)^[n] ⟨H,.seek,ledger0⟩).L.steps - ledger0.steps`.
Use dn, mn, o, the three projections of f.1.saved, f.2.1 and f.2.2.1.
For Span, change the endpoint test of f.2.2.2.2 from Eq t to
`fun w => w = t` by FixedSegment.bind with zero additional budgets
and `fun w e => FixedSegment.next e.symm`. Use k, the same trace,
p and q, and arithmetic for the two inequalities. ResultAt by itself
cannot supply AlignedAt. Also compare the setup budgets before weakening
a bound to PathWindow.setupCost, since rootSetup uses 403 + 74 times length.

### Owner and child insertion

Use B SignLogA5History2752.history and SignLogA5Front2752
`firstSeeks launch ready : ∃ s a b, Front x d w y u s a b`.
At that very pair a,b apply `bramcohen/astra-w19-a5-permit` `1f176a9d4`
SignLogA5OwnerRank2752

```lean
Front.ownerBudget {n : ℕ} (f : Front x d w y u z a b) (launch : Launch x d w)
  (init : nextBank .ht0 x.v) (progress : Advances x a b I)
  (start : I a b n) (limit : n ≤ 507441643) :
  pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580)
```

**Math.** Give a concrete I, initial nextBank and
`∃ n, I a b n ∧ n ≤ 507441643`, and prove
`∀ s t n, Held a b s t → I s t n → Phase x a b I s t n`.
This last statement is Advances. **Sol** for B SignLogA5Budget2752
`ownerBodyFromSeeks f tail` at the resulting budget. It supplies finished,
Succeeds with 700000359+1 for some (), and Miss with 700000359,
HasCounts and TopBank for none.

**Math.** On `bramcohen/w12-cap-walk` `3ab196cc6` SignLogCapOwnerClose2752
LogCap.OwnerStart.owner takes Walk to OwnerWithDecode at z tree h mark i j.
Prove Walk at those indices, namely

```lean
∀ fs p s t, Source z tree h mark fs i j p s →
  Start z tree h mark fs i j p s t →
  FixedSegment image h (Returned z tree h mark fs i j p) t 1938936 655300207
```

SignLogCapWalkPhysical2752.CacheOK.physicalLinks gives PathWire.MenuLinks t
given CacheOK q entry t, Valid g, Bounds g s, x17 = g.dest,
the low 32 bits of the cached pointers at both links, and
`∀ i, i < 2 → t.getMem (Stores.Cached.ptr g s i+56) ≠ 0`.
Establish these facts on the reached state and preserve the provenance
of the two cached children across insertions.

On `bramcohen/w8-child-insert-b` `ed91b01d9` SignLogCapChildTargetOwner2752,
Signer.Scan.Stores.Owner.LogRows.Installed.targetOwner takes BootPaths sk m,
the top evaluation at h, the mark pick, Reached at ref and OwnerReturn
at ref. Its conclusion is

```lean
let veto := referenceCarry reach back
let f := ownerHash p h
let origin := ownerState sk m sa a ref p h
∃ t, SearchStart (height p) (origin.setPC 0x69cc) t ∧ Installation (height p) t ∧
  ∃ pos : Position t, ∀ (tips : TipUnique (height p) f t) (old : Nat → Nat),
    let model : Data (height p) f t := ⟨pos,tips,old⟩
    (model.root.rootOf f).Good 0 → ¬ model.root.ovfOf f →
    Signer.OwnerMenu.Choices t → RingFields (PathWire.profile p) t →
    Prepared f veto (answer f p 0) ((model.root.rootOf f).order 0) origin
```

**Math.** Supply tips, old, Good, no overflow, Choices and RingFields
at the installed state. Keep ref distinct from ownerHash p h. This is
conditional Prepared. To use it *inside* paid2752, first factor its boot
dependency down to independently proved startup facts or derive the
installation directly. BootPaths already requires paid2752 on this route.

### Sign stack boundary

**Sol** for G1 SignLogCapSupply2752.supplied after these inputs

```lean
∀ i j t, Pay z tree h mark i j t →
  FixedSegment image h (LaunchHT2 z tree h mark i j) t 0 3075642
∀ i j l, Supply z tree h mark i j l
∀ i j t, AtRing z tree h mark i j t →
  FixedSegment image h (Cut (Ready z tree h mark) (i+1) (j+1)) t 2746229 688266438
```

It yields `PaidRows z tree h mark (AtHT0 z tree h mark) (AtRing z tree h mark)`.
**Math.** G1 SignLogCapComplete2752.Components takes
`FixedSegment image h (TopBack z tree mark) (Signer.Entry.treeState z)
609051 4408522852`. On B the same module requires
`FixedSegment image h (PackedTopBack z tree mark) (Signer.Entry.treeState z)
609051 4288985052`. Reprove the tighter bound (119537800 fewer).
For the stronger postcondition apply B SignLogIndexedBootReturned2752
packed_of_top_back with
`t.getReg .x10 ≠ 0 → chosenPair t = p ∧
evalWithAnswerFn h (root scanFull sk) = some p ∧ BootSpan (tailEntry sk m) t`
at the actual endpoint t. This supplies PackedChoice on success.
**Sol.** Use Components.assembly and
`termination_of_components (key : KeyEvidence images2752 A)
(paths : ∀ h x, Components h x) : images2752.Termination` after the image switch.
This separate resource proof is useful for shared execution lemmas.
Termination is no premise of X and cannot recover the query trace,
bank preservation, comparison at replacement hashes or the S11 decoder.

The critical order is to prove the common boot and bank facts first,
then the paired lower and owner invariants, then the paid scan and rows.
Only use the completed BootPaths downstream. Assemble C and R on the
capped image, then apply X with the two independent bills and G.
