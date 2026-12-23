# Checklist: everything between here and a 2,753-byte submission

The tree of things to be done. Items get split into sub-items as they become understood,
and are checked off when done. Started 22 December 2026.

**Marks.** `[x]` done: for Lean, on `main` with no open hypotheses; for paper items,
written and reproduced by a second party. `[~]` partly there: the note says how (written
but conditional, on a branch, building, or proved only for the 2,754 / 2,755 design).
`[ ]` not done. Only `[x]` counts.

**Count, 22 December: 9 of 80 leaf items checked; 19 more partly there.** Update this line whenever a box
changes. Leaf items are the lines with no sub-items under them.

Background and the record of findings: `docs/SKELETON.md`. The reduction as one theorem:
`docs/SECURITY_LEAF.md`.

## 1. Construction (the 2,753-byte design, on paper)

- [x] 1.1 Byte count: 22,023.99 bits, fits 2,753 bytes; exact replay reproduced
- [x] 1.2 Hypertree parameters fixed: moduli 124/56, digits 21/22/21/22, sums 436/396/434/397, skip the two largest digit values
- [x] 1.3 Few-time signature: unchanged from the present design
- [ ] 1.4 Narrowed accepted index range: choose the cutoff `u` (last, after the signing model prices the skip rule)
- [ ] 1.5 Resource estimates
  - [x] 1.5.1 Signing: static cycle model inside the cap (7.2 B cycles spare) at signer search `2^25`
  - [x] 1.5.2 Keygen: static model inside the cap
  - [ ] 1.5.3 Verify: call count is exactly at the limit; cycles never measured, only modelled
- [ ] 1.6 Estimate of true security (the design is to be judged on truth, not on proof ceilings)
  - [ ] 1.6.1 Few-time signature: true coverage at the binding window against the ~22,500 μG the proofs budget
    - [~] first estimate: mean 13,600 μG, max-form excess about 400 μG (one study, validated on small rings, not yet second-checked)
    - [ ] upper tail of the per-history coverage resolved (the max form depends on it)
    - [ ] second check by an independent method or party
    - [ ] same estimate for the leader's few-time signature
  - [x] 1.6.2 Hypertree: closed-form ledger; floor exact, 66.4 μG of interface slack, tails negligible; reproduced
- [ ] 1.7 Program images for 2,753 (keygen, sign, verify) built and hashed

## 2. Certificate field `security`

### 2.1 Prices: the six inequalities of the few-time signature (kept by the 2,753 design)

- [ ] 2.1.1 `late` (1,144 μG)
  - [~] direct piece, loads 3 to 6 (on the late branch)
  - [~] direct piece, loads 7 to 28 (generated modules, staged locally; building)
  - [~] incomplete piece, series route (on the late branch)
  - [~] projected piece (generated module)
  - [ ] lands on `main` with no hypotheses
- [ ] 2.1.2 `retained` (1,069.3 μG)
  - [~] warm proof at 958.920 (W7's branch; building)
  - [ ] terminal, current and due pieces against main's targets
  - [ ] raise main's warm target by 7.296 μG and re-prove the batched total
  - [ ] lands on `main` with no hypotheses
- [ ] 2.1.3 `three` (1,870.2 μG)
  - [~] grid (W2's branch; building)
  - [ ] grid cap and excess proof
  - [ ] lands on `main` with no hypotheses
- [ ] 2.1.4 `complete` (376.5 μG)
  - [~] invoice, conditional, on `main`
  - [ ] the 25 paid inputs, or one band lemma replacing them
- [ ] 2.1.5 `incomplete` (508.1 μG)
  - [~] ledger, conditional, on `main`
  - [ ] cell-check witnesses for loads 4 to 19, or one uniform inequality per band
- [ ] 2.1.6 `deep` (1,013.0 μG)
  - [x] exact common assignment exists on paper (1,011.37 μG)
  - [ ] regenerated endpoint table, or the looser table at +170.7 μG
  - [ ] the three short terms, which have no numbers yet
  - [ ] accounts proof on `main`
- [ ] 2.1.7 Assembly: the six give `Screened lo hi` under the two caps
- [ ] 2.1.8 Optional margin: direct outer bound, +60.65 μG (theorem stated on paper; all nine windows checked)

### 2.2 Reduction (the game argument): one conditional theorem, five premise groups

- [ ] 2.2.1 Leaf theorem taking the pooled price pair
  - [~] three variants written (Amine's branch; building)
  - [ ] outer bound generalized to a fixed loss of up to `2·2^-127`
- [ ] 2.2.2 Interface repair: consistency required only on selected, seen queries
  - [~] patch written, five modules (`bramcohen/valid-local`; building, 13,710 modules in scope)
  - [ ] lands on `main`
- [ ] 2.2.3 Group 1: data and outer transfer
  - [ ] domain, placements, short bank for the 2,753 service
  - [ ] top-selection miss paid inside the filtered trial (paper route written)
  - [ ] physical identification of the failure masks
- [ ] 2.2.4 Group 2: executions (`valid`, `compare`)
  - [ ] `valid` proved outright for the service
  - [~] outside-event case localizes to a real prefix (argument on paper, from lemmas on `main`)
  - [~] certificate case: transport to the winning table (written up)
  - [ ] certificate case: verifier descent
    - [~] rows 0 and 1 from the release invariant (written, conditional)
    - [~] the 44 lower rows and the guard from the same invariant (written, conditional)
    - [ ] the actual grants satisfy the release invariant (provenance below row 1)
    - [ ] owner-root correspondence
    - [ ] correspondence with the concrete verifier: decoder returns none yet accepted; submitted ticket uncovered; same salt, different response
  - [ ] byte binding for the concrete verifier
  - [ ] signer scan length `T = 2^25` used consistently
    - [x] retry certificate survives at `2^25` (`R^(2^25) = 2^-403.4`; bound `≤ 2^-389` unchanged)
    - [ ] every other `T`-specific inequality checked at `2^25`
    - [ ] the ~70 modules and the sign image changed
- [ ] 2.2.5 Group 3: the comparison of observed wins with kept wins
  - [ ] bound on wins that the filter discards (preferred route), or
  - [ ] receipts: per-slot classification with pointwise cover (fallback)
- [ ] 2.2.6 Group 4: `LocalMatches` for the 2,753 service (never proved for any service)
  - [ ] port codec, sums, gates, signer and call proofs (tens of hand-written modules; ~1,650 to rebuild)
  - [ ] call bound and retry agreement for every context
- [ ] 2.2.7 Second read of the paper lemmas (4 of 30 done)

### 2.3 Hypertree failure laws for the 2,753 trees

- [~] 2.3.1 Seven joint laws: proved for the 2,754 trees; 35 paper items for 2,753, 8 witnesses missing
- [ ] 2.3.2 The eight missing witnesses
- [ ] 2.3.3 Port to Lean

### 2.4 Top

- [x] 2.4.1 Top theorem `underAverage` on `main` (averaged form, every permitted row)
- [ ] 2.4.2 `security` for the 2,753 candidate: assemble 2.1, 2.2, 2.3

## 3. The other certificate fields (statements about the three program images)

None is stated for any candidate except `admission`, which is proved for the 2,755 images.

- [ ] 3.1 `admission` for the 2,753 images
- [ ] 3.2 `completeness`
- [ ] 3.3 `compressionBudgets`
- [ ] 3.4 `verificationCycles C`
  - [ ] choose `C`
  - [~] verify image: 2 of 30 sections covered; 8 more can reuse sign's theorems by instantiation
  - [ ] the uncovered core: unpack, few-time verify, hypertree verify, path slots
- [ ] 3.5 `verificationCycleLimit` (arithmetic once `C` exists)
- [ ] 3.6 `verificationCompressionLimit`
- [ ] 3.7 `termination`: every run of all three images under the cycle limit
  - [~] keygen whole-run theorem (2,754)
  - [~] sign whole-run theorem under one open hypothesis (2,754)
  - [ ] verify whole-run theorem
- [ ] 3.8 Assemble `Certificate candidate C`

## 4. Submission gates (absolute; held behind the proof)

- [ ] 4.1 Size: at most 32 MiB and 1,000 entries (now about 528 MiB)
- [ ] 4.2 Check time: at most 20 thread-hours (now about 35.5 h)
- [ ] 4.3 Memory: at most 24 GiB with no swap (one module exceeds it on Linux)
- [ ] 4.4 A fresh clone builds (generated modules reproducible from generators and checksums)
