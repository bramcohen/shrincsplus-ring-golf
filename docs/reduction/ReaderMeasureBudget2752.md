# Section 4 resource scenario

At e79812e90 count the files matching ReaderMeasure*.lean and
ReaderInstalled*.lean in src. Charge this inventory once at row
4 under G3.2. The former group has 60 files and 143021 bytes,
the latter 79 files and 359027 bytes. The combined 502048 bytes
leave 22240 bytes of the allocated 524288 before any pruning or
additional transcription. This counts the branch inventory,
including superseded routes. It omits as yet unwritten arguments
and families assigned to other sections. The 10 GiB column is
the planned per-process ceiling. No peak is established here.

Use the same sensitivity calculation as ReaderPhysicalBudget2752
at 066dd48af on bramcohen/astra-w19-supplier. Under separate
processes at 694.29/21 seconds each, 139 processes cost 4595.54
seconds against 460 allocated. This is a comparison scenario,
not a measurement. Contention, different declarations, export
and replay could all change this substantially.

The measure and lookup identities, couplings and transports
are exact. The local inequalities for live hits spend the
existing R10 fees inside the source bill. Do not add the bill
again. Thus zero means zero incremental μG, including on rows
that merely justify a charge accounted by another family. For
example the 24 exclusions enter readerGamma and the inflation
already appears in readerGamma' on the paying side. Dropping
the exclusion proof would also lose positivity of the conditional
denominator, so this is not a stand-alone relaxation.

One zero-cost optimization candidate is to group fifteen short
ReaderMeasure files (each below 2000 bytes) into five groups of
three where the dependency order permits, preserving namespace
boundaries. Budget 30 bytes per eliminated internal header,
or 300 bytes. At half the process cost attributed to startup,
ten avoided starts save 165.31 seconds. This is conditional on
the grouping passing the dependency, scope, heartbeat and peak
checks. With no startup overhead the seconds saving vanishes.
No change to a probability bound is required.

## Single receipt path for the mask plan

For the return-on-investment pass I recommend excluding the
duplicate ordered receipt implementation from the final route.
This is a source selection proposal. All files remain available
on the branch. The accounting below uses the file sizes at
71ea04776 and no import or build estimate beyond the original
shared process scenario.

The two sets below use names between ReaderInstalled and 2752.lean.

| Files | Count | Bytes |
|---|---:|---:|
| ReceiptBound, ReceiptBuckets, ReceiptIndex, ReceiptInduct, ReceiptSelect, ReceiptSteps, ReceiptSplit | 7 | 59555 |
| OfferOrder, OrderBudget, OrderTrace, Sequence, Win, Orders, FirstOrder | 7 | 29359 |

The original reason for carrying a second traversal was the
WinningOrder needed by the old plan in 4.5.1. The new proof
uses 4.5.7 instead. Merely deleting the traversal would also
delete LoggedAt needed by Catalog. The following construction
preserves that part using the strengthened receipt already
required for the lower nonce observation.

Use the namespace of ReaderInstalledReceiptSplit and AtPair
of NonceLowerReceipt2752 at 3cbcff74b. At the end of ringSplit
take the stronger success branch below, quantifying only the
variables not fixed by launch and cut. Here y abbreviates
(result x .ht0).2.2.

```lean
    ∃ v t s a b, ReturnedOffer x v t ∧ LoggedAt x v ∧
      Front x d w y u s a b ∧ ForwardStored x.h x.p x.entry s a ∧
      AtPair x a b v t
```

Take s,a,b,f,log from firstSeeksForward on launch and
cut.facts.2.1. Take rows from (RowRead.fromLog f launch log.erase).rows.
Use the strengthened f.receipts over this f. At success it
supplies the two physical prefixes and AtPair with exactly
a,b. Open AtPair once as right,h,c,k,roots,reads,chosen.
Construct AtSelection with the outer d,w,y,u,s,a,b, launch,
f, ready and this very tuple. Together with the two prefixes
this is ReturnedOffer. Construct LoggedAt with d,w,y,u,s,a,b,
right,f,launch,log,k. The final three conjuncts are f,log and
the original AtPair. Construct KeptHead with these same witnesses
and the lower searches before eliminating the strengthened
existential as in NonceLowerReceipt. Keep the failure branch of
R9aPaymentSplit, adding the mask conclusion at the still present
zero prefix as in ReaderNormalizedStart §5. Propagate the two
strengthened alternatives through launchSplit and paidSplit.
No ordered receipt continuation is required.

In ReaderInstalledCatalog.loggedPaidCallback use this paidSplit
in place of paidSplitForward. Drop OrderAt and orderWitness in
Prior, LookupGrid and CatalogGrid, substituting the accepted
mask hypothesis, failed-at-address elimination and final kept
proof from ReaderMaskPlan. No new search under a manufactured
first message is made. The original firstPaid file is left
in the counted inventory because other comparisons may still
use that construction. Keep PhysicalEvent and all Forward files
in this scenario as well.

The strengthened R9a route is shared with section 5. If that
change is made there once, allow an additional 8192 bytes in
one file for the section 4 projections and changed callers.
This allowance is a planning assumption slightly above the
7564 bytes of the entire earlier ReceiptSplit. Gross removal
of 88914 bytes leaves a net 80722 byte saving at this allowance.
One process in place of fourteen saves 429.80 seconds in the
original scenario. There is zero additional μG and no claimed
peak reduction. That leaves 421326 bytes in 126 files at
4165.74 scenario seconds before other changes. Do not add this
saving to another estimate already omitting the ordered path.
If the common R9a change requires a second traversal after all,
cancel the first seven-file saving and price its replacement
separately. This is conditional on the common source selection,
the dependent caller changes and later queue validation.

## Share the stamped row traversal with the original log

Trade flag F, spend 0 μG, save 37998 B and about 99.18 s,
medium proof risk. Only count this if the final manifest still
includes both versions. At a4412503b the following four files
total 40046 B. Names are between SignLogRingRead and 2752.lean.

|Trace|Clear|Search|Start|
|---:|---:|---:|---:|
|27800|3127|5773|3346|

The largest installed file is ReaderInstalledForwardTrace2752
at 28404 B. It already proves a strengthening of descendLogged
via descendForward, carrying actual seed reads and intermediate
words through all 44 rows. Keep this stronger version once.
The later ForwardClear, ForwardSearch and ForwardStart preserve
the stronger witness. The public consumer in SignLogRingReadSeek
only needs the following statement, in the scope of the old Start.

```lean
theorem firstSeeksLogged (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) :
    ∃ s a b, Front x d w y u s a b ∧ StoredLog x.h x.p s a
```

Obtain s,a,b,f,log from firstSeeksForward launch ready and return
⟨s,a,b,f,log.erase⟩ using ReaderInstalledErase2752. ForwardStored.erase
retains the same clearing endpoint and KeptCopy. Its descent projection
recurses on the stronger log, erasing each forward column in the
same row. Hence no run, time bound or equality of independently
chosen endpoints has to be reconstructed.

Keep the two short definitions CopiedLog and StoredLog beside
their stronger counterparts, in their original namespaces,
before the erasure proof. Move the displayed projection after
erasure. Retain any required shared declarations before that
proof to avoid a cycle. No other proof consumers of loggedSearch,
paidLogged, clearLogged or descendLogged were found outside the
four files on this branch. Allow 2048 B in one additional file
for definitions, projection and rewiring. Four processes down to
one saves 3 × 694.29 / 21 scenario seconds. Debit the saving once
on the SignLog side or by moving the common implementation there
and charging its byte increase against the reader cut. This is
disjoint from the fourteen Receipt and Order files. If the old
path is already absent, the incremental saving is zero. No Lean
timing, closure or peak check is claimed.

## Share repeated scopes in the surviving reader files

Trade flag G, spend 0 μG, save up to 42912 B and about 1273 s,
high integration risk. This replaces the earlier fifteen-file
grouping estimate in full. It excludes every source in the
fourteen-file receipt proposal and every SignLog source in F.
Do not add savings for these same headers from a global bundler.

Run python3 -I -B docs/reduction/scripts/ReaderGroups2752.py on
the inventory at 271b49ae3. The 125 surviving sources before the
new receipt wrapper have 413134 bytes. The script compares exact
leading sequences after the first namespace, including its paired
closing line and consecutive open, option and noncomputable section
commands. It stops before local declarations. It does not compare
dependencies. Choose the largest incremental byte gain among pairs
of groups at each step, with a scenario cap of five sources and
24000 input bytes per group. No optimality claim. The SHA256 of
the proposed group lines in script order including LF is
`8611fed3f444bdceba41d42ffe5a195c16d749d769f8f36deda7ea4dac500f09`.

|Alternative|Groups changed|Processes avoided|Net B saved|Scenario s saved|
|---|---:|---:|---:|---:|
|Only groups grossing at least 3000 B|6|21|30389|347|
|At least 1000 B|9|29|35499|479|
|All positive candidates|38|77|42912|1273|

For example Evidence, Expanded, Panel and Prior share 2097 B
per duplicate scope. They cost 19700 B before grouping. Sharing
the common commands once removes 6291 B before reserve.
The six largest cases give most of the source return. Across
the full plan the gross saving is 45376 B. Reserve 32 B per
removed process for paired local section boundaries. For g ≥ 2
members, g pairs of section and end cost 12g ≤ 32(g−1) bytes.
When noncomputable section is common, close it once outside
these local sections and remove the redundant closing commands
without taking credit. Keep variable, attribute, private helper
and print-axiom scopes local. Debit any required disambiguation,
renaming or external boundary separately. Preserve the order
of declarations required by the proofs, regardless of the
alphabetic order printed for reproducibility.

The common-scope change leaves each mathematical statement and
proof intact provided name resolution, instance selection and
options agree. The script is a screening estimate only. Drop or
split groups that cross a dependency boundary, change resolution
or exceed the memory ceiling. Recompute the gain by charging
one copy of the shared prefix per surviving group. The time model
attributes half of 694.29/21 s to startup, zero if all the cost
is elaboration. Neither the source projection nor timings are
validated until queue checks on a selected closure.

## Pass the reached write directly

Trade flag W against the G3.2 inventory, spend 0 μG, save
20057 B and 165.31 scenario seconds before G. Medium proof risk
given the shared issue_advance of NoncePanelPrior2752 at 567c91994.
Names between ReaderInstalled and 2752.lean at ab47d9504 are
Active, Evidence, Prior, Lookup, LookupGrid and Recover. Their
sizes 3331, 4346, 5210, 2976, 5397 and 2893 sum to 24153 B.
This set is disjoint from the fourteen receipt and order files.
Keep Output, RunGrid, CatalogGrid and the full catalog comparisons.
Reserve 4096 B in one file to move routeRows unchanged and adapt
the write argument. This includes no credit for shortening the
surviving files. If charged separately debit implementation of
the shared issue_advance on its own side.

In the namespace and variables of ReaderInstalledRunGrid take
the following argument to runGrid in place of PriorEvidence.

```lean
(write : ∀ (z : carrier rows Q sites × Half × Half)
    (_ : (installedDraw rows Q sites back).usable z.1),
  let w := runTrial rows Q sites back inside z
  ∀ t < w.N, w.Agree t → w.Active t →
    IsSign w.p w.tree w.x t → w.Agree (t+1))
```

In assembleGrid pass write directly where advance was applied.
This is exactly the old conclusion of advance, including the
usable guard. To construct write for the installed application,
introduce z,u,t,lt,ag,act,sign. Set ω to ⟨z.1,u⟩ and specialize
runMatch at the final routed rows and ω, with the scan proof
for z.2.1,z.2.2, bank inclusion for the salt wire and the given
message inclusion as in advance. Apply issue_advance at this
Match, selector none, ag, act and sign. For the remaining supply
introduce m,k,es,rel,node and the successful output, evaluation
and kept proof. The opening equation comes from the accepted
mask at this winner. At the same output use the OnIssued
projection, routing, and Matches.project for the pack equation.
The two depend on this one issued key. These are exactly the
physical premises of NoncePanelPrior, with no preceding universal
offer projection or separate choice of head. This is conditional
on constructing that supply, including the failure exclusions,
and keeping the accepted and active tests distinct. No general
theorem producing PriorEvidence follows.

For the combination with G remove these six files before sharing.
Four affected groups lose 2 × 2097, 1443, 2 × 1519 and 971 B of
gross repeated scope respectively. Keep the old common prefix
for each remaining group. Removing six boundaries refunds 192 B
of reserve. Thus G drops by 9454 B to 33458 B and avoids 71
starts. W plus adjusted G saves 53515 B and about 1339 s.
The reader inventory after these and the 80722 B receipt saving
is 367811 B. This is outside the S gap unless the same files
are evidenced there. The old shadow SignLog route in F is
separate.
