> Superseded on 23 December 2026 by [docs/CHECKLIST.md](../CHECKLIST.md), which is the status view.
> Kept as a record; do not update it.

# Roadmap: what is done and what is left

Status as of 23 December, read from `main` at `9360cfe90` and the unmerged branches named
below. [`CHAIN_PLAN.md`](../CHAIN_PLAN.md) remains the price sheet.

**The target** is one Lean term: `ShrincsGolf.Certificate candidate C`
(`src/ShrincsGolf/Statements.lean:69`), eight fields, inside three packaging gates.

**Where we are in one paragraph.** One field (`admission`) is proved. One field (`security`)
has nearly all of the work and is reduced to seven named open items: six price inequalities
and one reduction. Five fields have no statement for the candidate anywhere, on `main`, in
the staged private modules, or on any of the 351 unmerged branches. Nothing assembles the
`Certificate`. The proof closure is far over the size and time gates.

## Progress

A number here moves only when something lands on `main` after compiling. Work that is
written, conditional, or on a branch does not move it. That is deliberate: it is why the
numbers are small, and it is the honest measure.

| measure | done | of |
|---|---|---|
| Certificate fields proved | 1 | 8 |
| security: open items closed (six inequalities, one reduction) | 0 | 7 |
| security: price targets certified, μG | 0 | 5,990.417 |
| fields 2, 3, 4, 6, 8: statements written for the candidate | 0 | 5 |

Waiting to land, which is where the recent work is:

| what | where | size |
|---|---|---|
| `late` closed, no hypotheses | `w6-late-assembly`, compiling | 1,144.000 μG, 1 item |
| the other five inequalities, each conditional | `w2-three`, `w6-complete-prefix`, `w7-warm-midpoint`, `w5-owner-followups`, `w3-deep-start` | 1,341 files |
| the reduction, written | `amine`, compiling | 1,573 files |

Log. Add a row whenever a number above changes.

| date | modules on `main` | items closed of 7 | μG certified | note |
|---|---|---|---|---|
| 17 Dec | 10,132 | 0 | 0 | public `main` starts; the chain `batchedFit` to `Ledger.security` is already in place with its hypotheses open |
| 21 Dec | 14,020 | 0 | 0 | conditional forms of `complete`, `incomplete` and `late` land |
| 23 Dec | 14,128 | 0 | 0 | `late` closed on a branch; this page written |

Read plainly: since 17 December `main` grew by about 4,000 modules and no top-level item
closed. The work exists, about 5,900 files of it, on unmerged branches as conditional
theorems. The limiting step is closing and landing, not writing. One branch takes the lead
build roughly a day to compile.

Words used below, and nothing stronger is meant:

- **proved**: a theorem on `main` with no open hypotheses.
- **conditional**: a theorem exists; its listed hypotheses are not discharged anywhere.
- **written**: on a branch, not yet compiled by the lead build. Not evidence of correctness.
- **not started**: no statement found.

## 1. The eight fields

| # | field | status | what is left |
|---|---|---|---|
| 1 | `admission` | proved (`Alias29Images.lean:226`, a staged file, not in public `src/`) | publish the file and the three image hashes |
| 2 | `completeness` | not started | statement and proof for `candidate` |
| 3 | `compressionBudgets` | not started | statement and proof for `candidate` |
| 4 | `verificationCycles C` | not started; no `C` chosen | choose `C`; prove every verify run costs at most `C` |
| 5 | `verificationCycleLimit` | arithmetic once `C` exists | `C ≤ 2755 * VERIFICATION_CYCLES_PER_BYTE` |
| 6 | `verificationCompressionLimit` | not started | statement and proof for `candidate` |
| 7 | `security` | conditional; section 2 | six inequalities and one reduction |
| 8 | `termination` | not started | every run of all three images below `CYCLE_LIMIT` |
| | `Certificate candidate C` | not started | assemble the eight |

Fields 2, 3, 4, 6 and 8 are statements about what the three RISC-V images do. No field is
stated for the candidate, but whole-run theorems exist on `main`: keygen is covered with no
hypotheses (`keygenPhysical`), sign is covered under one open hypothesis (`Links`), and
verify has only three section theorems. Verify is the least covered image and carries three
of the five fields. The breakdown is in `docs/SKELETON.md` on branch `bramcohen/skeleton`.
`security` alone is an upper bound that a scheme which never signs would also satisfy, so it
does not stand in for them.

**The target is 2,753 bytes. The candidate in Lean is 2,755.** No 2,753 parameters or images
exist in Lean. The six price inequalities are about the few-time signature, which the 2,753
design keeps; every field about the images, and the reduction, would be redone.

## 2. The security field

The whole field is one statement, written on `bramcohen/amine`
(`Uniform2754LedgerBatched.lean`, `security_of_batched`):

```
Inputs batchedTargets            five price inequalities      (2a)
largeBill (during deepRate) ≤ …  the sixth, "deep"            (2a)
ideal, out, fund, kg             the candidate's programs     (2b)
red                              a reduction for every player (2c)
  ⊢ candidate.Security
```

It composes three theorems already on `main`: `batchedFit`, a Ledger constructor
(`Ledger2754.unscaled`, one of five on `main`), and `Ledger.security`.

### 2a. The six price inequalities

The pool is 6,237.840 μG. The targets pinned in Lean spend 5,990.417 of it and leave
247.423 μG unallocated; `batchedRoom` proves that arithmetic on `main`. So the budget
closes. What is open is proving that each bill is below its target.

| inequality | target μG | status | best statement | open |
|---|---|---|---|---|
| `three` | 1,870.231 | not on `main`; conditional on a branch | `byGrid`, `bramcohen/w2-three` | `cap`, `bound` |
| `complete` | 376.549 | conditional on `main` | `complete`, `Uniform2754CompleteInvoice.lean:77` | `Paid i` for 25 rows; row 0 written on `amine`, routes for the other 24 on `w6-complete-prefix` |
| `incomplete` | 508.130 | conditional on `main` | `checkedInvoice`, `Uniform2754IncompleteD1CellCheck.lean:52` | `hasPrices` (lives in a generated file kept out of git); a `CellCheck` for every active cell |
| `late` | 1,144.000 | closed on a branch, build in progress | `weightedLateClosed`, `bramcohen/w6-late-assembly`, no hypotheses | finish the build (1 of 5 final modules compiled); commit or regenerate two generated modules |
| `retained` | 1,069.326 | open | `batchedRetained`, `bramcohen/w7-warm-midpoint` | `Current` (written on two w7 branches), `Due guide E`, a terminal bound. That branch proves warm 958.920, not the 951.624 on `main`: re-pin (reserve becomes 240.127) or prove the tighter number |
| `deep` | 1,012.982 | open | `deep_of_accounts`, `bramcohen/w5-owner-followups` | ten hypotheses. The strongest bound on `main` is 1,798.640, which is not enough |

Certified against targets: 0 of 5,990.417 μG on `main`. `late` adds 1,144.000 when it lands.

### 2b. The candidate's programs: proved

`Ledger.direct` (`Alias29ColumnKeygen.lean:27`) fixes `ideal := machinePrograms candidate`,
which settles `out` and `fund`, and takes `kg` from `KeyFloor.three`.

### 2c. The reduction: open, and the hardest item

Needed: for every player and every `3 ≤ Q ≤ 2^127`, a `Screen (machinePrograms candidate)
player Q` (`Alias29ColumnScreen.lean:18`). Nothing on `main` or on any branch constructs one.

`bramcohen/amine` has 1,573 files written toward it, 1,511 marked untested by their author,
none compiled yet. No `Screen` field is supplied there in a form that plugs in:

- `includes`, `bound`, `prior`: not addressed.
- `traces`: assumed, and for a different amount (a stake whose average dominates, not the
  actual payoff).
- `laws`, `rest`, `small`, `other`: assumed.
- Named open premises underneath: the coupling of the real and reference games, that the
  player never reads a secret address (the player-path exception), signer uniformity, signer
  failure, the paid loop, and independence of the adversary's view from the hidden half.
  The counting step for the last one is written (`union_singletons`).

## 3. What has actually been compiled

"On `main`" and "compiled by the lead build" are different things, and the second is the
smaller set.

- The eight price modules the forecast cites have never been built by the lead build. Their
  closure is 8,210 modules, 1,061 of them staged private modules, and 3 in subdirectories
  that the build tool cannot yet resolve.
- Branch work is checked one lane at a time at about 4 modules a minute. `w6-late-assembly`
  is at about 5,000 of 12,243; `amine` at about 6,000 of 12,554. Nine other lanes are parked
  with 3,500 to 5,000 modules each already cached.
- A fresh public clone cannot reproduce these builds: 65 modules on 5 branches, and the
  price closure above, need staged private files.

## 4. Packaging gates, after the proof

| gate | limit | measured | note |
|---|---|---|---|
| source size | 32 MiB | 541.6 MiB | 503 MiB is literal tables; decision of 18 Dec is to generate them in Lean |
| entries | 1,000 | 12,603 | hardest gate; no plan yet |
| time | 20 thread-hours | 36 to 46 h | |
| memory | 24 GiB | fits if built one module at a time | |

## 5. Order of work

1. Land `late`: finish the build of `w6-late-assembly`, merge.
2. Merge the five-file Ledger composition from `amine` once it compiles, so `main` carries
   `security_of_batched` and the seven open items are visible as its hypotheses.
3. Close the other five inequalities, each from its branch: `retained` (w7), `deep` (w5, w3),
   `three` (w2), `complete` (w6, amine), `incomplete` (D1).
4. The reduction (2c).
5. Scope fields 2, 3, 4, 6 and 8. Until this is scoped the distance to the target is unknown.
6. Assemble `Certificate candidate C`.
7. Gates.

Items 3, 4 and 5 are independent of each other.
