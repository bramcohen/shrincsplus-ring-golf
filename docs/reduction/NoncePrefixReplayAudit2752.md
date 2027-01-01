# Audit of the reached-prefix signing auxiliaries

Source at `17882727c0` on `bramcohen/astra-w23-normalized`, based on
`752b4c1cab`. Compared with `NoncePrefixMask2752.md` at `84a36cb82f`
and `NonceWinnerInstallation2752.md` at `140467e51a`.
The verdicts below concern the stated source implications. VM acceptance,
axiom output and closure of checklist R.13.4.3 are separate.

## Hypotheses and verdicts

`ReturnChoice.Source` contains the menu, seed, hash, raw table, salt and
pair. These fields exclude the signing acceptance predicate.
`s.Reached D w m y` requires `s.Fits D w`, an agreed and active sign
node for `m`, actual successful evaluation yielding `y`, and retention
of its place. `Fits` includes the fixed point, equality of the kept and
active predicates, top coefficient and scan equalities, salt and message
query membership, and an attached row with salt and domain agreement.
`Receipt.At` matches key, hash, message, roots, place, salt, word and
output bytes. In the table, these are the installed predicates in
`Uniform2752NonceReachedCatalog` and `Uniform2752NonceReturnRelation`.

| Module and theorem | Parameters and hypotheses | Verdict |
|---|---|---|
| `Uniform2752NoncePrefixMask` · `prefixMask_iff` | Type `V`, source `s : Source V`, domain `D`. The forward implication assumes one predicate accepting every `Wins` place and rejecting every `Before` place. The reverse assumes their disjointness for the same source and domain. | **SOUND as stated.** The witness is `Wins`. The two inclusions give the forward implication and also ensure leastness pointwise. |
| Same · `wins_active` | `V, s, D`; `p : P` and `win : s.Wins D p`. | **SOUND as stated.** A reached witness gives retention, and its fit identifies retention with the source's active predicate. |
| Same · `Reached.prefixOpening` | `V, s, D`; type `Ω`, length `N`, draw `B : Draw Ω Empty V N D`, usable row `ω`, halves `a,b`, trial `w`, signing record `r`, message `m`, output `y`. Proof inputs `reach : s.Reached D w m y`, `x : r.Match s.menu s.hash w B ω a b s.seed`, `off : r.selector = none`, `pair : r.pair = s.pair`, `mask : s.PrefixMask D r.accepted`. | **SOUND as stated.** The receipt's winning index determines the scanned prefix. For each earlier pick the mask excludes its place, and the owner address equality suffices for the missed condition. The winner is in the mask. The lookup equality uses the same panel salt and frame. The proof does not need a classification after the winning index. |
| `Uniform2752NoncePrefixIssued` · `issuedEvidence_of_prefixMask` | Shared assembly parameters below, then `messages : ∀ r m, msg r m ∈ D` and `mask : ∀ t, (issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t).PrefixMask D (paidOrderedRows d (offerInputs input f) hb Q t).signing.accepted`. | **SOUND as stated.** For each usable triple and agreed active sign node, `directScan`, `runMatch`, `fitted` and `activeTop` construct the reached witness. Salt membership follows from `hb`. Apply `prefixOpening` using that member's mask and `orderedCatalog.pack` using `reachedStart_offer`. Both parts use the same member and output. |
| `Uniform2752NonceReachedReplay` · `ReachedShots.replay` | `V, s, D`; `tr : s.ReachedShots D`. Expanded, for any trials `w,v`, messages `m,n`, outputs `y,z` and two reached proofs, fix a receipt `l` with `l.At s v n (issuedKey v n z) z`. For all paid trials `x,u` with the two `FirstTrial` witnesses at the same pair, word and picked place, every `Shot x L` for a reading `L` yields a reading `M` with `Shot u M`. | **SOUND as stated.** The two fitted top equations give the normalized trials, and the receipt supplies the common pick. Convert the actual success to a shot, apply `tr`, and convert the resulting shot to a replay at the target message and hash. |
| Same · `ReachedReplay.prefixMask` | `V, s, D`; `tr : s.ReachedReplay D`. Expanded, given `w,v,m,n,y,z`, two reached proofs and any receipt `l.At s v n (issuedKey v n z) z`, the visit using `w.sk`, `m`, `l.x.r`, `l.x.a` and `v.place n z` succeeds under `w.h`. | **SOUND as stated.** From a winner and a conflicting earlier pick, take a receipt of the winner. The supposed earlier pick yields a `Blocked` witness via `Earlier`. The assumed replay contradicts it through `notBlocked`. |
| `Uniform2752NonceWinnerInstallation` · `winnerSource` | Shared assembly parameters through `Q`, then member `t`. The type and body omit `sites`, `back` and `inside`. | **SOUND as stated.** Updating `signing.accepted` leaves the source's six projections definitionally equal. The ordered data and compiled menu use the unchanged seed and ordinary background. |
| Same · `winnerAccepted` | Shared assembly parameters through `Q`, then member `t`. The type and body omit `sites`, `back` and `inside`. | **SOUND as stated.** The catalog changes and direct row projection leave the acceptance field equal to the original source's `Wins`. |
| Same · `issuedEvidence_of_winnerReplay` | Shared assembly parameters below, `messages : ∀ r m, msg r m ∈ D`, and `replay : ∀ t, (issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t).ReachedReplay D`. | **SOUND as stated.** With the new data, the two definitional equalities reduce the required prefix mask to `ReachedReplay.prefixMask`. The conclusion is `IssuedEvidence` for the rows built from `winnerData`; the old draw's premises still need separate evidence if it is kept. |

## Shared assembly parameters

* Types `J,Z,R`, instances `Fintype Z`, `DecidableEq J`, `Fintype R`,
  `F : J → Failures`, `T : Tags J Z`, adversary `a : Adversary size`,
  `D : Finset Query`, and `MemberTab (Member F T a D R) D`.
  The last instance supplies the ordinary table at each member.
  The revision adds it explicitly to the offer and installation interfaces.
* `input : ShrincsGolf.Input legacy2752.sizes .sign`, `d : DirectData (Member F T a D R)`,
  `f : OwnerInputs (Member F T a D R)`, `hb : Bank.book ⊆ D`, and `Q : ℕ`.
  `DirectData` supplies a row, cache, quarter examination, profile, cap,
  release and catalog. `OwnerInputs` supplies start, higher predicate,
  and one- and two-slot words. The offer construction fixes the start
  through `offerInputs`. The other data remain parameters.
* `sites : ∀ sk b, request (installationSeed sk) b ∈ D`,
  `back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D`,
  and `inside : trialSites a Q ⊆ D`. The same sites, fallback table and
  domain define the usable draw and trial throughout. Message membership
  is a separate proposition supplied to both evidence theorems.

## Checklist boundaries

* **R.9.3.A** records `Uniform2752NonceMemberCarry.paidCells_offer`.
  The audited opening and issued proof use the same reached-offer
  construction, with `reachedStart_offer` and the installed cells.
  Neither evidence theorem takes `ReachedPaidCells` as an extra hypothesis
  or calls `paidCells_offer` directly. The checklist row supplies local
  paid cells, which do not relate reached outputs for different messages.
* **R.13.8.1** records `ReaderPopulation2752.gridBounds_of_place_pop`.
  In the checklist it is a declared premise of R.9.3.A. It is not a
  binder or invoked theorem of these auxiliaries. The concrete grid
  population and matched member table remain necessary when installing
  their assembly arguments. Supplying grid bounds alone does not prove a
  common prefix mask or cross-message replay.
* **R.13.4.3** remains open. The older checklist tracks
  `issuedEvidence_of_direct` with its `ConcreteDirectSpec.h_prod`
  input and R.13.4.2/R.13.4.4. The new path can replace the prefix-mask
  obligation only after instantiating the new rows and proving replay
  for each installed member. Neither evidence theorem supplies those
  inputs or transfers later reader and fee proofs to `winnerData`.
* **New OPEN inputs.** `PrefixMask` for the installed accepted
  predicate, or the alternative `ReachedReplay` for each member
  before installing `Wins`. `ReachedShots` is a sufficient,
  still-open way to prove `ReachedReplay`. Its quantifiers allow
  `m ≠ n`. A same-message transfer result cannot instantiate this
  step. Any supplies of `d, f, sites, back, inside, messages` and
  `MemberTab` still need to match the chosen physical population.

Every audited theorem requests an axiom print in source. No kernel
or VM result is claimed by this audit.
