# Skeleton: the whole certificate from its leaves

**Target: 2,752 bytes since 23 December (the 2,752 candidate; details in the private repository). This document describes the 2,753 line, now the fallback.**

`src/Uniform2754Skeleton.lean` (on branch bramcohen/skeleton, not on main; not yet publicly readable) states one theorem, `certificate_of_leaves`, that derives
`Certificate candidate C` from every item not yet proved. This page lists those items, what
each breaks into, and what evidence exists. The aim: every leaf stated in Lean and checked
numerically before bulk proof effort is spent on it.

Status of the skeleton file itself: written 23 December, not yet compiled.


Written arguments from earlier rounds, by part: [CARRIED_ARGUMENTS.md](CARRIED_ARGUMENTS.md).

## Map (read this first; updated 22 December, evening)

**Target.** 2,752 bytes since 23 December (the 2,752 candidate; details in the private repository); this map describes the 2,753 fallback line. The only candidate that exists in Lean
is 2,755.

**Construction.** The existing few-time signature, unchanged, with a hypertree tweak:
tree sums 436/396/434/397 with the two largest digit values skipped (rule not located in a source, checklist 1.2); signer search
shortened to `2^25`; one accepted index range to be narrowed (cutoff `u` not chosen, checklist 1.4). On paper only.

**Stages: approach → estimate of truth → math → Lean.** The checklist has items with no row here (1.2, 1.3, 1.3a, 1.4, 1.7, 2.1.7–2.1.9, 2.2.7, 2.2.8, 2.4.1, 2.4.2, 3.8, 4.1–4.4); the checklist is the complete list.

| part | approach | estimate | math | Lean |
|---|---|---|---|---|
| Size (2,753 bytes, fallback line) | done | exact count, reproduced 22 Dec on the current layout; the 2,549 / 204 split and the rerun not yet shown in a script or record (checklist 1.1, partial) | written; partial until that record is shown (checklist 1.1) | not started |
| Signing and keygen time | done | static cycle model; signing 7.2 B cycles inside the cap (projection; evidence not found, checklist 1.5.1) | call bounds on paper | whole-run cycle bounds proved for the in-Lean (2,755) images, sign under `Links` at fuel 2^26; port not started |
| Verify time | done | 0 spare calls at 2,753, one over the 2,752 allowance of 2,257 (checklist R6, 3.6; 24 Dec); cycle model only, no measurement | 8 of 30 routines share a label with sign routines, whose theorems are already stated over an arbitrary image (`CodeAt`); reuse needs instantiation and the 30 verify location lemmas, which exist only in the excluded `Alias29Sections` (checklist 3.4; 24 Dec) | 2 of 30 routines covered |
| Hypertree security | done | closed-form ledger: floor exact, 66.4 μG of interface slack, tails negligible; reproduced (checklist 1.6.2) | 31 items on paper (see "thirty-one numbered items" below); the 8 missing witnesses are eight endpoint groups, five with paper routes, three open (checklist 2.3.2) | 2,754 laws proved; port not started |
| Few-time signature security: the six prices | done | proofs are within 1.0 to 1.4× of the model they were written against; first estimate of the truth: mean 13,600 μG, max-form excess about 400 μG, not second-checked (checklist 1.6.1) | complete for one (P3; P4 has O3 open as mathematics, P5's warm proof is at 958.920 against 951.624 booked and its terminal sum is open; checklist 2.1.1, 2.1.2; 24 Dec); `three`, `complete` and `deep` have open inputs, deep partial on paper (checklist 2.1.3, 2.1.4, 2.1.6) | `complete`, `incomplete` conditional on main (neither builds from a fresh clone: the excluded EdgeTable; the uncommitted D1 catalog); `three` merged on main at 211d92210 with grid cap and excess proof open (checklist 2.1.3); late, retained building on branches |
| Reduction (the game argument) | done | n/a | one conditional theorem, six premise groups (`docs/SECURITY_LEAF.md`); open: the kept-win coupling behind the receipts (checklist 2.4.2), 11 R1 obligations with no argument, five R2 verifier-descent gaps; the probability bound is dropped (2.2.5; 24 Dec) | top theorem and most machinery on main; unproved inputs as in checklist 2.4.2; interface repair on main 24 Dec (`ed8ba760c`, pins `3c5b91943`; checklist 2.2.2) |
| Certificate (eight fields) | done | n/a | n/a | no field concluded on public main for any candidate; admission reported proved for the 2,755 candidate in the excluded module `Alias29Images` (`tables/EXCLUDED.csv:215` records only the exclusion; not built from a fresh clone); keygen and sign whole-run fragments for the 2,755 image only; verify none; nothing for the 2,753 fallback or the 2,752 candidate |

**Progress ladder.** The μG room is margin, not progress; it moves both ways. Progress
is rungs climbed on this fixed list. Rungs: 1 math complete; 2 Lean written; 3 compiles
in a sound build on a branch; 4 on `main` with no open hypotheses. For the present
few-time signature, which the 2,753 design keeps (its booked prices move with the scan point; checklist, "What a second scan point touches", 24 Dec).

| item | rung, 22 Dec | what the next rung needs |
|---|---|---|
| price: `late` | 2; the 22 Dec isolated build of the closure was not sound, 3 failed (checklist 2.1.1) | the late lane to finish with the generated high-load modules |
| price: `retained` | 2, build for 3 running | lane to finish; the 7.296 μG warm decision; `Current` or the `retain` route; the terminal sum (checklist 2.1.2) |
| price: `three` | 1 to 2: opening merged on main at 211d92210; the cap (mathematics) open; no bridge to the top's `three` on main (checklist 2.1.3; 24 Dec); allowance tables committed without a generator, their 1,500 cell prices from an unreproduced floating-point computation | grid cap and excess proof |
| price: `complete` | 1 to 2 (conditional on main; `cell` is mathematics, checklist 2.1.4; 24 Dec) | the 25 paid inputs, or a band lemma replacing them |
| price: `incomplete` | 1 to 2 (conditional on main) | `book : hasPrices` and 2,016 `CellCheck` witnesses, loads 4 to 28, not written (checklist 2.1.5) |
| price: `deep` | 1 to 2 | booked 1,012.982, not proved; lowest literal supplier on main 1,361 (`repriced`, conditional); endpoint choice (a) or (b) open; three short terms modelled at 17.97 μG and cut tables regenerated, their Lean not written (checklist 2.1.6) |
| reduction | below 1: one conditional theorem, hard steps open | the kept-win coupling behind the receipts (checklist 2.4.2), the 11 R1 obligations with no argument and the five R2 verifier-descent gaps (the discarded-win bound is no longer needed: the kept filter is dropped, checklist 2.2.5) |

Total: **0 of 7 at rung 4; 0 of 7 at rung 3 (`three` is merged at 211d92210 but its cap is open mathematics, checklist 2.1.3; 24 Dec); 2 builds for rung 3, of which late's last isolated build was not sound (checklist 2.1.1).** Of the
other seven certificate fields, 1 (`admission`) is reported proved for the 2,755 candidate in the excluded module `Alias29Images` (`tables/EXCLUDED.csv:215` records only the exclusion; not built from a fresh clone), not on public main; 1 (`verificationCycleLimit`) is arithmetic once `C` exists; 5 have no statement. Everything
specific to 2,753 (hypertree port, images) is at rung 1 or below.

| date | at rung 4 | at rung 3 | note |
|---|---|---|---|
| 17 Dec | 0 | 0 | public `main` starts |
| 21 Dec | 0 | 0 | conditional forms of complete, incomplete, late land on `main` |
| 22 Dec | 0 | 0 | three branch builds running; reduction reduced to one theorem with six premise groups |

**Room.** Estimated +60 to +136 μG at the 2,753 point, against the 6,237.84 pool of `pooledBoth` (checklist A3, 24 Dec). `batchedRoom` proves 247.42 μG against that pool only, on booked figures that rested on unproved moments; the top theorem on `main` uses the 5,765.19 pool and rejects the batched figures by 225.23 μG (docs/TOP_OF_CHAIN.md section 4); `allPagesFit` on `main` gives the 6,237.84 pool, and only the top restated on it is off `main`. 339 with
the narrowed index range, on the same basis. Nothing spent yet; but on fresh moments `deep` is 77 to 144 μG over its booking (checklist R5, 2.1.6).

**Open items that could change the picture.**
1. The hard math in the reduction: the kept-win coupling behind the receipts (checklist 2.4.2), the 11
   R1 obligations with no argument, and the five R2 verifier-descent gaps; the discarded-win bound is dropped (2.2.5; 24 Dec).
2. True security has first estimates only: few-time signature mean 13,600 μG, max-form
   excess about 400 μG, not second-checked (checklist 1.6.1); hypertree ledger reproduced (1.6.2).
3. The kept-run interface on main: repaired and landed 24 Dec (`ed8ba760c`, pins at `3c5b91943`;
   checklist 2.2.2); a keep that means a real win is still to be shown (checklist 2.4.2).
4. Verify time has no measurement.
5. Submission gates (32 MiB, 20 thread-hours, 24 GiB) are far from met and held behind
   the proof.

**The list of what is left, with boxes to check: `docs/CHECKLIST.md`** (see its count line for the
current tally). That file is the progress document.

**Where things are.** This file, below the map, is the running record in the order
findings arrived, including corrections; `docs/SECURITY_LEAF.md` is the reduction as one
theorem; `docs/CARRIED_ARGUMENTS.md` maps older arguments; `docs/archive/ROADMAP.md` is
the earlier Lean status, superseded by `docs/CHECKLIST.md`, the status view.

## What is fixed and what is not (Bram, 23 December)

- **Well worked:** the lower blocks. Their sizes went through many iterations with
  security estimates.
- **Not set in stone:** the exact structure overall, which may still be optimised, and
  above all **the integration with the hypertrees**, which was a quick update after the
  last record broke and has had much less work.

Consequence for this document: where a proof obligation in the upper trees or at the
seam between the halves is awkward (the release rule, the price interface, the keygen
compression budget, the sign cycle bound), changing the design there is a legitimate
move, to be weighed against proving the design as frozen. `archive/Uniform2753Frozen.md` is the
2,753 fallback design, not a constraint.

Why (Bram): the ring layer structure is the idea of this project; the hypertree part has
always been "do some stuff, copy whatever tricks the leader is using", so it has had far
less focus and guidance. Working rule (Bram, same day): there is no need to copy the leader; their
choices are a useful reference because they are doing something right. The design we
have may be tweaked, especially in the hypertrees, where a tweak gives more security
room or enables a simpler proof.

*How far the leader's hypertree is from fitting (W2, 23 December, exact integer products
on the wire, ring layer unchanged; reproduced by the lead from `uniform2753_ht_swap.py` (private repository, branch bramcohen/w2-reduction)
at private `bramcohen/w2-reduction` `88fabe8b1`: 2,755 / 2,754 / 2,754 / 2,754 / 2,753
bytes along the five rows).* Substituting the leader's
hypertree as it stands overshoots the 2,753 wire by 6.11 to 8.02 bits (worst case needs
2,755), and needs 2,275 verification hash calls, 17 over. Our deviations each buy part of
that back, cumulatively:

| step from the leader's hypertree toward ours | excess bits, worst case |
|---|---|
| leader's hypertree unchanged | +8.02 |
| field multiplier 135 → 131 | +2.94 |
| our moduli | +2.56 |
| our sums and cuts | +1.99 |
| doubled HT1 / HT2 leaves | −0.0065 (fits, the known spare) |

So every one of the four deviations is needed to reach 2,753; none is incidental.

*Our few-time signature against the leader's, in numbers (W2, same day).* On wire the
two are nearly the same size: our fields are 6,741.14 bits against their 6,742.26
(1.13 smaller), offset by one more salt bit, 0.17 at the top and carry rounding, a net
+0.026 bits. The leader already spends 22,031.995 of 22,032 bits, so the 8 bits the
hypertree must give back are simply the one byte of the record we are trying to beat (2,753-line analysis; a 2,753 entry was accepted on 23 December and the target is now 2,752 bytes, see the checklist's target note),
not a larger few-time signature. On security, in μG (10^-6·2^-127): our per-query floor
`c` is 977,099 against their 948,148, ours larger by 28,951; their strong-window total
is about 999,895 or 1,136,969 depending on the bound; our 22,400 pooled and 40,000
linear terms are smaller than their excesses numerically but are different inputs to
different bounds, so **no ordering of total security follows from these figures**.

*Through one bound, proved side, interim (W2, 23 December; full table to follow).* The
ring layer's `B` in the leader's max-form, recovered from `Alias29Moment.measured` at the
centre before rounding, with `P = 22400r + 3200(r² − r)` and
`B ≤ 977099.24 + P + 0.0125 + f`:

| window | ours, μG | leader's, μG | ours lower by |
|---|---|---|---|
| their reference (H / signed band) | 999,881.24 | 999,895.08 | 13.84 |
| the long window (O) | 1,068,264.44 | 1,136,969.41 | 68,704.97 (6.0%) |

A conditional key average on our side against their strong reference keys. So as
**proved**, the two few-time signatures are worth the same at the reference window and
ours is about 6% better at the long one: the advantage the design is expected to have is
not visible in what is proved at the point that sets the size.

**Filed and reproduced (`Uniform2753CommonBound.md` (private repository, branch bramcohen/w2-reduction), `uniform2753_common_bound.py` (private repository, branch bramcohen/w2-reduction),
`34199c461` (private repository, branch bramcohen/w2-reduction); exact rational replay rerun by the lead; no sampled inputs; ceilings under
different key hypotheses, so differences of ceilings, not of actual coverage).** All
nine windows; H is the closest, and ours is lower at every one, by 14 μG at H rising to
68,705 at O.

**Reading it as floor plus excess shows the advantage, and where it went.** At H:

| | floor `c` | excess over the floor (the few-time signature's coverage charge) | total `B` |
|---|---|---|---|
| leader | 948,148.15 (= 256/135 halved: node radix 135) | 51,746.93 | 999,895.08 |
| ours | 977,099.24 (= 256/131 halved: node radix 131) | 22,782.00 | 999,881.24 |

So the ring layer's proved coverage charge is **44% of the leader's** (28,964.93 μG
less), and that advantage has already been handed over: it pays, almost to the μG, for
the higher floor that comes with lowering the hypertree radix from 135 to 131, which is
the single largest wire saving on the sheet (5.08 bits). This is Bram's principle in the
present design: the few-time signature is more secure, and the surplus was spent making
the hypertrees smaller. What is left over at H is 13.84 μG.

*Cautions on that reading (W2).* The 44% is a ratio of **allowed excess ceilings**, the
caps each proof budgets for, not of measured coverage; and the ceilings do not by
themselves show that the radix change was paid for by the ring layer, only that the two
budgets come out equal. What is exact: H is the window that binds our final inequality
(`Moment.Headroom.valid`), with 0.1243 μG to spare there as relaxed, or 52.22 μG if
`Alias29Moment.measured` is carried through unrelaxed; the other windows clear by 238
to 18,284 μG. So the ledger caps (22,400 / 3,200 / 40,000) are fitted to the headroom at
H, and the price room is room inside those caps.

**Correction to the figures above (W2, 23 December).** The comparison and the radix
table were traced through the legacy route (`Alias29Moment` / `Headroom`, cap 22,400,
cutoff 0.78). The live route (`strongSchedule` → `singleRow` → `FinalWindow` →
`HeaderLedger.ledgerFunded` → `HeaderWindows`) uses cap 22,451 and cutoff
`(151/138)·0.78`. On it, at H: allowed excess **22,833.55 μG** (not 22,796), total
`B` 999,932.79, which is **37.71 μG above** the leader's signed `B` (not 13.84 below),
and the final inequality (`HeaderValid`) clears by 0.67 μG. H still binds. The "52.22
unrelaxed" figure was legacy only; repricing consumed 51.55 of it. Composition of the
excess at H with physical totals `L = 4,977.43` and `D = 1,012.982` and scale
`s = 151/138`: `r·a + r²·d + 100`, with `a` = 12,628.38 (the nine-window mean term) +
2,787 (paired) + `s·L` + 0.157 and `d` = 109 + 101 + `s·D`; carrying the booked targets
through gives 22,538.92, i.e. 294.63 μG under the live cap (273.71 pooled room + 20.93
high). So most of the excess is the mean term and the fixed pieces, and the six prices
enter through `s·L`. W2 also notes: no measured full coverage distribution has been
identified anywhere in the sources.

*The observable at H, for the truth estimate (W2, source audit of `dd389224` (not found, to be traced)).* Fixed
key; tape of `n = 2^40 + 611,382,492` iid accepted draws, uniform on the live set
(`Uniform2754DrawLaw:38-56`); `p` = acceptance odds (`DrawExactDraw:12-13`); given the
tape, `C` = the law-weighted share of tickets for which every one of the 44 places is
valid (or place 0 with digit 0) and the terminal guard holds, against the set of tickets
read at the same place (`Alias29ExternalEvent:29`, `Uniform2754FinalEvent:28-52`); the
quantity is `E[max(c, p·C)]` on the whole tape, not divided by `n`.

*Proof ceilings against the archived model values (W2; private
`archive/Uniform2754ChainRimPostLagInputs.md` (a copy is on main: docs/archive/Uniform2754ChainRimPostLagInputs.md) at `8d1c34f0e` (private repository, branches bramcohen/amine-s1-Locate2Active and bramcohen/amine-s1-Locate2Panel)).* The six prices are close to
the model they were written against: late 1,142.51 against 824.39 (ratio 1.386),
retained 1.037, incomplete 508.13 against 481.77 (1.055), complete and three
essentially 1; the mean term 12,628.38 reproduces as an exact integer sum. So **the
proofs are tight to the model; if there is a large gap to the truth it is in the model
itself** (the envelope it uses for coverage), not in the Lean on top of it. None of
these is a measurement of the full maximum, and no perfect-proof gap or radix-step count
can be read from them.

*The largest piece of the excess (W2).* The 12,628.38 per `r` is the **clipped direct
lane**, not a mean (the unclipped lane is 26,119.89). It bounds
`repair + min(direct, first)` by `repair + direct`, then sums price × unit cap × the
lane rate over three widths and loads 1 to 28, scaled by `151/138`. The lane rate is a
stored conditional moment envelope averaged over the initial follower count. The stored
envelope reproduces exactly; **what no source gives is the expectation before the
envelope**: the true `E[min(direct, first)]` or the actual clipped ticket contribution.
This is the number the truth estimate should target first: more than half of the
allowed excess at H rests on it.

**Rule (Bram, 23 December): "For the design we should be looking at truth."** The
figures in this subsection are ceilings from our present proofs, some of which are
known to be loose, so they measure the proofs and not the construction. Design and
parameter choices are to be ranked on estimates of true coverage; the proved figures
say how much of that truth the proofs currently capture, which is a proving-phase
question. The radix table below keeps its arithmetic (floor and wire bits per radix are
exact) but its "excess" column is to be compared with an estimate of the ring layer's
true charge, not with the 22,796 μG our proofs budget.

**The exchange rate between ring-layer coverage charge and hypertree wire bits (W2,
exact arithmetic at window H; `Uniform2753Windows.md` (private repository, branch bramcohen/w2-reduction), `uniform2753_windows.py` (private repository, branch bramcohen/w2-reduction),
`88e93670d` (private repository, branch bramcohen/w2-reduction); no claim that other radices satisfy the proof).** Holding the total at the
leader's signed `B`:

| node radix | floor, μG | excess the few-time signature may use, μG | wire bits saved against radix 135 |
|---|---|---|---|
| 135 (leader) | 948,148 | 51,747 | 0 |
| 134 | 955,224 | 44,671 | 1.25 |
| 133 | 962,406 | 37,489 | 2.52 |
| 132 | 969,697 | 30,198 | 3.79 |
| **131 (ours)** | 977,099 | 22,796 | 5.08 |
| 130 | 984,615 | 15,280 | 6.37 |

So one radix step is worth about 1.27 to 1.29 wire bits and costs about 7,200 to 7,500
μG of allowed excess. The next step, 131 → 130, would need the ring layer's charge cut by
a third (7,516 of 22,796 μG) for 1.29 bits. Against that scale the phase-two room
(248 to 339 μG as estimated then; current room: checklist risk row A3, estimated +60 to +136 μG) is about 4% of one radix step: the room is the right size for proof
simplification, not for another wire move. A further byte (8 bits) is not reachable by
this exchange at all. Tweaks
have to be found inside or beyond this set, not by retreating toward the leader.

*Verify: the eight routines shared with sign are word-for-word identical (Dan, 23
December, computed by `seam/cmp_images.py` at private `uniform2754-d1end` `95b23ca36`;
not rerun by the lead).* `hout_nodem`, `hash_merge_m`, `run_chain`, `leaf_pos`,
`divmod_128_64`, `build_dp0_only`, `fold_buf`, `run_fold`: 236 words, 0 differing between
the verify and sign images; six of them also identical in keygen. Every `jal` inside them
stays inside its own routine, and the common data block and `ro` sit at the same absolute
addresses in both images. Limits: conditional branches and `jalr` were not decoded; a
routine's end is taken as the next label; not checked that the sign theorems for these
routines assume nothing about the caller or the sign-only table. If the sign theorems
are restated over a generic image (the pattern `CheckFull.full` already uses), verify
coverage goes from 2 to 10 of 30 sections and from about 377 to about 613 of 1,843 words.
The uncovered core (`unpack_sig`, `bgs_verify`, `ht_verify`, `path_slots`) is untouched.

*Follow-up (Dan, `eade5c3bf` (private repository, branch danieljperry/uniform2754-d1end); decoding computed, theorem hypotheses read).* **Nothing
has to be restated:** all eight routines already have a theorem over an arbitrary image
with a `CodeAt image base CODE` hypothesis on main (`houtNodeM_spec`, `merge_run`,
`runChain_spec`, `leafPos_spec`, `divmod128_64_spec`, `Dp.build_run`, `foldBuf_of`,
`runFoldHigh_of` / `runFoldLow_of`); the sign files only instantiate them. What verify
lacks is the instantiation, about one line each, using the location lemmas `Sections`
has for all 30 labels (30 `verify_CODE_*_at` theorems, but only in the excluded module `Alias29Sections`, not on main; the eight specs themselves are on main over an arbitrary image, e.g. `src/Alias29TreeDouble.lean:23-24`, `src/Alias29TreeChain.lean:335-336`; see checklist 3.4). Decoding: no `jal` inside any of the eight (calls out are
by `ecall`); each ends in one `jalr x0, x1, 0`, a plain return; all conditional branches
stay inside their routine except one, `run_fold` to `fold_go`, a single `jal` whose word
differs per image because it jumps back to `run_chain` at a different distance. That is
the one image-specific hypothesis (`FoldAt`, for the low path of `run_fold`), supplied in
sign and keygen as a literal with two `rfl`. None of the hypotheses names the sign image,
the sign-only table or a return-address constant. Not checked: that the fixed absolute
addresses in `hout_nodem`, `hash_merge_m` and the table addresses of `build_dp0_only`
are valid in the verify data layout beyond the common block, and that verify calls
`leaf_pos` and `build_dp0_only` with the same layer tables.

*Sign cycles: room exists under a cutoff already on main (W2, same day, reading).*
`Alias29Cycles:82-83` has a sign bound (arithmetic only: the module states no machine-execution premise or conclusion, `src/Alias29Cycles.lean:3-4`; checklist 3.3, 3.7) with the block count cut at 94,561,149 that leaves
19.6 billion cycles of room, and `Alias29Powers:85` with `Alias29Retry.cutoff_finite`
prices the event of exceeding that cutoff at most `2^-388`. So if repricing for 2,753
presses on the sign cycle limit, a block counter enforcing the cutoff is available, at
the cost of a completeness abort and a separate security coupling. Preferred: stay
uncapped if the new bound fits.

### Hypertree choices with the ring fixed: ruling (23 December)

From W2's `Uniform2753Integration.md` (private repository, branch bramcohen/w2-reduction) (`88fabe8b1`), ranked by proof work saved. **The
lead adopts the first two; this is the 2,753 fallback design.**

| # | choice | effect | cost to establish |
|---|---|---|---|
| 1 | **adopted:** keep the 124/56 profile, 12-leaf grouped packets, skip-only limit of two, and prove security through `underAverage` | zero wire or call change; the release bound is 24 disclosed starts per packet inside the existing 25-coefficient budget, with no random overflow argument | distinct points, consistent repeated openings, physical release; all hit and rejection rates repriced; the skip predicate's cycle cost |
| 2 | **adopted:** keep 26 attempts, uncapped | no new cache invariant | reprice the full bound; a metered stop (19.6 billion cycles of room, exceedance ≤ 2^-388) only if that fails |
| 3 | held in reserve: moduli 120/58 | +0.0033 spare bits, +91 signing reserve, −64 keygen reserve | reopens HT0 and top lists, storage, top label proofs |
| 4 | deferred: one polynomial per tree | saves 1,599 calls per lower attempt and 282 at top | about 40.5 against 2.3 billion evaluation cycles; new evaluator, addresses, overflow and release proofs |

**Sign cycles under the adopted design: an estimated overshoot, open (W2, same day;
a conservative port of `Alias29Cycles` with the frozen list caps, not an image
measurement).** About 69.92 billion at 2^26 digest frames and 26 attempts, about 1.20
billion over the cap. Three ways out, none chosen yet:

| option | saves | touches |
|---|---|---|
| digest fuel 2^26 → 2^25, 26 attempts kept | 8.39 billion cycles; exhaustion ≤ 2^-483 per message, retry plus exhaust ≤ 2^-175.7 overall (replayed in the cost script) | the line length `2^26` is the game parameter `T` of `config` (`Alias29External.lean:42`) and appears in 86 source files on main, 35 of them `Uniform2754*` (count of 23 December; the later site map in checklist 2.2.4, signer scan length, counts 228 lines in 104 files): the ring-layer security statements are stated at 2^26. Unless signer fuel can be decoupled from the game's line length, this reopens the half we are keeping fixed |
| metered stop at the block cutoff already on main | 19.6 billion | a counter in the signer, a completeness abort, a security coupling; no game parameter changes |
| moduli 120/58 | +91 compressions of signing reserve; cycles not estimated | HT0 and top list, storage and label proofs |

**Resolved on paper, adopted (W2).** The game keeps its full `2^26` line; the actual
signer is shown an identical prefix of length `2^25`. Not by monotonicity
(`event_mono` only enlarges covered sets, not adaptive transcripts) but by the existing
first-touch debit of reduction lemma 14: `Uniform2754FinalRetry.lower` is quantified over
every prefix length, and gives short-failure `≤ R^m + tilt^21 < 2^-272` with
`R = 1 − 1/120000`, `tilt = 1/8192`, `m = 2^25`. Until that event the first live answer,
salt and repeat cache are identical, and the event is charged once inside the existing
`q·2^-272` allowance. No change to the game parameter, no new loss term. Needs one small
local lemma and the same physical prefix alignment lemma 14 already needs (the workload as later mapped is larger and the sign image changes: checklist 2.2.4, signer scan length). Projected sign
cycles: 61.53 billion, 7.19 billion under the cap (a projection; the 7.2 billion spare is unchecked pending a citation, checklist 1.5.1).


The 584.63 μG of lower price room (a superseded figure; current room: checklist risk row A3) is not spendable on any of these: it cannot pay for
bits, cycles or a new exceptional event. It stays as margin for the prices.

Leader and vendored results that transfer as generic ingredients: `Alias29PortNode.pT_le`,
`PortProb.pr_prod_le` and `ex_pull`, `PortRaw.node_raw`, `PortAll.pr_join` and `cnd_ge`,
`BlindGameR97.hqStep_phi_le` and `signStep_phi_le` (for the fixed-horizon induction).
None supplies the mask law, physical placement, execution or release for the new layout.

### The design as a constraint problem (Bram, 23 December)

Bram: "This is a bit of a linear constraint problem on signature time, verification
time, signature size, and security level." So the hypertree choices are to be read off
one sheet: each limit with its slack, and each design knob with what it moves in every
limit.

**The objective, in two phases (Bram).** First, in the construction: get every
constraint running right up against its limit, so that security is maximised; slack left
in size, signing time or verification time is security not bought. Second, when
proving: trade as much proven security as possible for a simpler, faster, smaller
proof. Proof size and checking time are constraints of the same kind (32 MiB and 1,000
entries, 20 thread-hours, 24 GiB).

Read against that, the adopted design is **not yet tuned**: it leaves 7.19 billion sign
cycles, 627 (superseded; checklist 1.3a: strict total 65,520.71 of 65,536) and 233 compressions and the verify rows unspent, while security room is
what phase two needs most. Slack under the adopted design, from today's figures (all estimates on paper
unless marked):

| limit | cap | slack now | source |
|---|---|---|---|
| signature size | 2,753 bytes = 22,024 bits | +0.0065 bits | integer product, reproduced |
| security, prices | pool 6,237.84 μG | +584.63 μG against the quote (superseded), conditional on six price inequalities; 247.42 after the batched targets (proved, `batchedRoom`), both against this `pooledBoth` pool; the top on `main` has the 5,765.19 pool and is 225.23 over (docs/TOP_OF_CHAIN.md section 4); estimate +60 to +136 (checklist A3, 24 Dec) | upper chain item 22 |
| security, upper-tree failure laws | seven `(d, k)` pairs, masses `2^-24`, `2^-160` | unchanged under limit two: stage bounds 0.66–0.86 of `2^-B`, so the same `d = 2^B − 1` with `B` = 19 / 23 / 28 / 34, given the same placement witnesses | same; Amine confirms `d := 2^B − 1` in `Row.test` and that `k` is free |
| sign compressions | moment 65,536 | 65,414.155, a reserve of 627 calls (977 before limit two) (superseded; checklist 1.3a: strict total 65,520.71 of 65,536) | `Uniform2753LimitPrice.md` (private repository, branch bramcohen/w2-reduction) |
| keygen compressions | 395,263 | 395,030, reserve 233; no source for 2,753 (evidence not found, checklist 1.5.2; the proved deterministic bound 491,162 exceeds 395,263; 24 Dec) | same |
| sign cycles | 2^36 = 68.72 billion | +7.19 billion with digest fuel 2^25 (−1.20 at 2^26); a projection that may overcharge padding and miss new instructions | same |
| keygen cycles | 2^36 | large (0.17 billion used in the 2,755 model) | `Alias29Cycles.fixed` |
| verify hash calls | 2,258 | 0 spare at 2,753 (checklist 1.5.3); one over at the 2,752 allowance of 2,257 (checklist 3.6, R6; 24 Dec) | open |
| verify cycles | limit | unmeasured | open |
| proof size | 32 MiB, 1,000 entries | far over on the table route (about 528 MiB, scope not stated, checklist 4.1; excluded modules under the top theorem 114.91 MiB, checklist 4.4; 24 Dec); needs under 1 MiB of the excluded corpus on the ledger route | memory; phase two |
| proof check time | 20 thread-hours, 24 GiB | over: no measurement of the present top closure; 34.38 CPU h summed over 1,812 modules in `data/build_timings.csv`, 24.0 h for the old final closure (checklist 4.2); two stage modules, `Load15Stage1` and `Load21Stage1`, measured above 24 GiB on Linux as single trees on 18 Dec, both now cut into quarters on main; quarters measured on macOS only (3.51 to 3.79 GiB footprint), none on Linux (checklist 4.3; 24 Dec) | memory; phase two |

Knobs with known exchange rates so far: moduli 124/56 → 120/58 (+0.0033 bits, +91 sign
compressions, −64 keygen compressions); limit on largest digits 2 → 3 (+0.0068 bits of
words, up to −30,764 sign compressions); doubled HT1/HT2 leaves (2 bits for 2 verify
calls); field multiplier 135 → 131 (5.08 bits); digest fuel 2^26 → 2^25 (+8.39 billion
sign cycles, if the game's line length can stay); metered stop (+19.6 billion sign
cycles for a 2^-388 event and a coupling proof). The full knob-by-limit matrix is
assigned to W2.

**Correction (Amine): the price ledger is not independent of the upper trees.** Two
quantities in it carry tree sizes: `acc` (`Alt131.lean:77`, built from the top-layer
sizes 39 and 135, `Q2` and `K_MSG`), which scales every unit cap, and `npos`
(`Alt131.lean:68-71`, built from the widths 512 / 992 / 512 / 412 and the deep counts
512 / 960 / 512 / 312), which multiplies the table prices. So ledger fields mean, reg, hc
and localPrice depend on them; pool, hd and the two sign fields do not. For 2,753 the
grid and cells stay, but whether `acc` and `npos` are unchanged has to be checked, and
any hypertree knob that moves them moves the prices. They belong in the matrix as a
column. W2 confirms both are numerically unchanged for the adopted design: the same
39, 135, `Q2 = 16773` and 4379 give identical acceptance, and `npos` = (78517370880,
27783069696, 838860800) from unchanged deep counts. So the price room carries. Amine also
settled that `Site` (`Fin 2049`), `width` (16, 32, 64) and the 44 route bits are
ring-layer constants. Which copies the ledger uses (Amine, reading): `Short2755.npos`
and `Short2755.acc` (`src/Short2755.lean:67-76`); `Alt131.acc = acc` is proved in
`Targets.lean:10-11`, while equality of the two `npos` copies holds by identical source
lines only, with no theorem. The 2,754 modules redefine neither. So a design that moved
the tree sizes would have to change exactly `Short2755.lean:67-76` and the Alt131 copy.

First phase-one finding (W2, to be sized): `Uniform2753TopScan.root_paid` gives
`717·2^-142` for the top miss before `emptyBound` rounds it up to `2^-132`, a factor
1,024/717 = 1.43 (0.51 bits) on the top term given away by rounding; what that is worth
in the final inequality is pending. The
signer-fuel lemma is filed as R14a and upper-chain item 34 (`c6dd232c8` (private repository, branch bramcohen/w2-reduction)).

Phase-one candidate A (W2, from a full retry replay; not yet filed, gates being
checked): move one unit of digit sum from HT0 to HT3, sums 435 / 396 / 434 / 398, with
the same moduli, caps and ring-layer statements.

| limit | adopted | candidate A |
|---|---|---|
| wire spare | 0.0065 bits | 0.0138 bits (as reported: "+0.013829") |
| sign compression reserve | 627 (superseded; checklist 1.3a: strict total 65,520.71 of 65,536) | 284 |
| keygen compression reserve | 233 | 233 |
| verify hash calls | not restated | 2,258, at the cap |
| key-mass exponents (strong / usable), using the checked stage bounds as denominators | 25.88 / 164.79 | 26.52 / 168.03 |

(The 627 and the 284 were priced on the pilot's uncompressed children and are not re-priced on the committed arrays; checklist 1.3a.) So 343 calls of signing reserve buy 0.64 and 3.24 bits on the two key-mass bounds; no
gain on `c`, the prices or the top term. All seven existing `(d, k)` pairs still hold.
Separately, taking `root_paid` unrounded gives the top term 132.51 bits where 132 is
charged, free.

**Candidate A is worth nothing in spendable units; baseline kept (W2's own sizing).**
On main `reducedTier = 1 + 3·massBound`, and `tier − reducedTier` is 2.26e-7. A's
tighter masses would move that by 1.75e-8, about 17 parts per billion of `q·2^-127`; the
existing theorem unchanged gets exactly 0 μG and nothing on `c`. The loss allowance is
used to about 1e-31 of its size, and the unrounded top term saves a fixed
`0.0094·2^-127`. **So the key masses, the loss allowance and the top term do not bind.
The security currency is the price pool and the per-query charge `c`**, and unspent
signer work should be converted there or not at all. A's wire spare is 0.0138 bits total.

What `Row.test` needs per layer (Amine, reading; values checked once by exact integer
arithmetic): with `NS ≤ NX`, (i) `(NX − NS)·10^7 ≤ q·NX`; (ii) `(q/10^7)^14 ≤
1/(2^B (2^B − 1))`; (iii) `quant + 2^-86 + miss ≤ 2^-B`; (iv) the gate side conditions.
(ii) has plenty of room (about 2^-98 against 2^-38); (iii) is the sharp one. A limit-two
rule replaces `rule_counts` (`Alt131.lean:50`) and must recheck (i), (iii) and the three
room bounds on `KH·NS`.

The price check itself (`Uniform2753LimitPrice.md`, `uniform2753_limit_price.py`, private
`bramcohen/w2-reduction` (private repository) `95a937305`) is a paper work model, no image or Lean claim. **Not
reproduced by the lead:** the script reads Lean sources across the private tree and did
not run from an extracted copy.

### The constraint sheet, and what phase one found (23 December)

`Uniform2753Constraints.md` with `uniform2753_constraints.{py,json}` at private
`bramcohen/w2-reduction` (private repository) `2039b40ae`. **Rerun by the lead in a clean directory with the
JSON alone; the table reproduces.** 40 neighbouring designs recomputed (not derivatives):
each root modulus ±1, each sum ±1, each cut, leaf calls, limit 2/3/4, group 11/13,
attempts 25/27, fuel 2^24/2^26, meter, node radix 130/132. A paper work model; new
machine instructions unpriced; a local comparison with no claim of global optimality.

Remaining slack of the base design:

| wire | sign compressions | keygen compressions | sign cycles | keygen cycles | verify calls | verify cycles |
|---|---|---|---|---|---|---|
| +0.0065 bits | 627 (superseded; checklist 1.3a: strict total 65,520.71 of 65,536) | 233 | 7.19 billion | 68.5 billion | **0** | 7,556 |

**Finding 1: the construction is already at the wire where it counts.** Verify calls
bind exactly, the byte product nearly binds, and the sign reserve is one move wide:
every neighbour that gains wire bits either breaks the sign reserve (sums −1: −731 to
−1,118), costs a verify call, or fails a stage test. Only cycles are unspent.

**Finding 2: with the ring-layer statements fixed, nothing converts signer work into
the binding security terms.** `c = 2^-127.0334` is set by the radix; extra honest
attempts do not lower a maximum per-query charge; the pool is set by the ring layer and
the acceptance constant; more offers buy about 0.000026 bits per draw. The masses, loss
allowance and top term can improve but do not bind.

**Finding 3: one exchange does exist, through digest acceptance (W2, paper model, not
reproduced).** Lowering acceptance makes every unit cap smaller and costs signing
compressions, not cycles; fuel does not bind.

| knob | sign reserve after | pool gain | needs |
|---|---|---|---|
| `K` 4379 → 4350 (K must move in steps of 29) | −305, infeasible | 4.69 unscaled μG per unit of `K` | n/a |
| `Q2` 16773 → 16713 (reject the last indices at the same limb check; `Q2` is independent of `Q3`) | +125 | about 73 unscaled μG | fresh physical draw, mark and carry statements; the scale and header ledger; retry and schedule arithmetic |
| `Q2` → 16699 | +8 | about 90.9 unscaled μG, or 27.6 μG if only the 6,237.84 slice scales | same |

Rate: 1.223 unscaled μG per unit of `Q2`, conditional and linear only locally. So the
627 calls of signing reserve (superseded; checklist 1.3a: strict total 65,520.71 of 65,536) are worth roughly 28 to 91 μG of price room, at the cost of
restating the acceptance constant through the ring-layer scale, as the 2,754 retarget did
with 4379/4002. Held as candidate B: taken only if phase two shows the room is needed.

How the acceptance scale was moved last time, hence what candidate B would touch (Amine,
reading only). `scale = 4379/4002 = 151/138` is the ratio of digest acceptance between
the 2,754 and 2,755 digests. The whole ledger scales, not just the pool slice:

- **exact scaling theorems, no assumptions** (`Uniform2754DrawScale.lean:15-23`):
  acceptance, copies and odds each equal `ratio ×` the old one;
- **old statements consumed scaled:** the pass chance, the price partition, every unit
  cap (`unitCap = ratio × Load.unitCap`);
- **identical, not scaled:** the conditional draw law (`same_draw`, `same_batch`), which
  is why the ring-layer price proofs on the draw side were reused unchanged;
- **budget side:** table costs multiplied by `scale`, and `Ledger2754.unscaled` divides
  back, so the old ledger consumers see unscaled amounts;
- **re-proved by hand:** the odds and pay caps against the new acceptance, the early
  price tables, the whole signing certificate, and about a dozen literal constants
  (`Margin`, `Budget`, `Ledger`, `HeaderLedger.gain`, `Signing`).

**Candidate B is a pure ratio change, and is adopted in principle (W2's reading of
`DrawExactDraw.countLive:23-38`; lead's ruling).** `countLive` fixes place, label, route
and ranks and sums over `z : Fin 98791` and `j : Fin 16773`, with exactly one matching
`z` per `j`. Restricting to `j < u` multiplies it by `u/16773` for every test and mask,
so the conditional law of an accepted ticket is identical and `copies = 151·u`. The whole
direct ledger scales, except the fixed `pad` and header. Exact gain at `u = 16699`:
**90.92 unscaled μG** for 619 of the 627 calls of signing reserve (superseded; checklist 1.3a: strict total 65,520.71 of 65,536); `u = 16698` fails the
signing moment. Frequency needs only `u ≥ 14006`.

Why adopt: it is the one place phase one found a constraint not yet at the wire that
buys the binding currency; the scaling mechanism already exists on main; and the signing
certificate and the literal constants must be redone for 2,753 in any case. Working
value: `u` is fixed last, once the signing work model includes the skip predicate and
any other unpriced instructions, at the smallest value the moment then allows (16,699 on
today's model; 16,713 would keep 125 calls for about 73 μG). Price room on today's
model: 584.63 + 90.92 = about 675.5 μG, conditional as before (against the quote; 247.42 after the batched targets, docs/TOP_OF_CHAIN.md section 4; B rests on the superseded 627, checklist 1.3a).

Cycles do not convert to wire bits: the best found is 0.00003 bits. The only wire trade
is HT3's fourth modulus 56 → 57, +0.0255 bits for 32 sign and 32 keygen reserve.

**Consequence.** Phase one for the hypertree side is essentially done: keep the base
design. Buying more security means retuning the ring layer itself (block sizes,
acceptance, radix), which is Bram's side of the design, or converting the unspent cycles
into wire bits by some mechanism not on this sheet. Phase two therefore starts from the
room that exists: 584.63 μG of price room against the quote, conditional (superseded; 247.42 after the batched targets, both against the `pooledBoth` pool; the top on `main` is 225.23 over its 5,765.19 pool; docs/TOP_OF_CHAIN.md section 4).

### `deep`: a partial exact assignment, 8 of 11 premises (lead's agent, 23 December)

Estimate-of-truth entry for P6. Exact integer and rational arithmetic throughout the
comparisons; **no Lean run**; files in `lead-build/deep-assign/` (not in any repository; local to the lead's build machine) (`REPORT.md`, scripts,
per-cell tables, input hashes). Headline arithmetic rechecked by the lead.

**Result: deep = 1,011.366566 μG, which is 1.615 μG under the 1,012.982 target, with cap
margin +1,641,662 ticks, and the 247.42 μG reserve (against the 6,237.84 pool of `pooledBoth`) untouched.** (Superseded: on fresh moments `deep` is 77 to 144 μG over its booked figure, and the booked 1,012.98 never rested on a proved census bound; checklist R5, 2.1.6.) It is not the theorem as
stated on the branch:

- the endpoint table must be regenerated: the ceiling of the exact fold price on 369
  rows, the Dual value on the other 221 (30,774 ticks);
- the gap must be the adjusted invoice 501,217,897 through the sibling theorem
  `deep_of_allocated`, not the literal `gapFee` of `deep_of_accounts`.

| premise | verdict under the assignment | smallest margin |
|---|---|---|
| `hp` | holds against the exact fold (the public table fails on 444 of 1,296 cells) | +0.0011 ticks |
| `hr` | budget met with equality; 1,857 cell inequalities not re-evaluated | 0 |
| `ht` | holds | 0.399 × 2^-25 |
| `gap`, adjusted | holds on 129 loads and 3,354 dates (literal: 18 loads over) | +0.54 ticks |
| `start` cost | holds with equality; cover not evaluated | 0 |
| `fine`, `coarse` | hold | +9.05, +17.22 ticks |
| `cap` | holds | +1,641,662 ticks |
| `shortFine`, `other`, `short` | **no two-sided check exists**: 558 + 2,784 + 64 numbers that had never been produced (since then the sizes-3-to-6 slice of `other`, 1,024 cells, has been regenerated, not in Lean and not a two-sided check; checklist 2.1.6, R5) | n/a |

Scout against Dual, explained: both are valid upper bounds on the same fold. Scout
evaluates it directly and is within about one tick of the exact price on every cell; Dual
never evaluates it and bounds it through a backward induction whose root bound is 10 to
12 times the true mass. Dual is what Lean can check today (endpoint option (b), the fallback; the working direction is (a), checklist 2.1.6) (599 per-row modules); under
the Dual table `deep` is about 1,182 μG, over by 170 μG, which the reserve would cover,
leaving about 78 μG (against the 247.4 batched reserve, before the 7.296 μG warm re-pin of checklist 2.1.2). Three endpoint tables are in circulation (old 9.4 M ticks, Scout
23.6 M, Dual 202.6 M), which is why the premises clashed as booked.

Open risk, floating only: if the three short terms must be re-priced with the fresh
moments, the fine side rises by roughly 30 to 55 μG; the reserve covers it (first estimate, superseded: checklist 2.1.6 has `shortFine` alone at 40 to 66 μG on fresh moments and `deep` 77 to 144 μG above its booked figure, R5; whether the room covers it is risk row A3). Assumed, not
checked: that the fold dominates the physical price (`ProjectedSound`, a hypothesis on
both routes; on main it follows from the per-cell `CensusRow` by `projectedSound_of_census`, `src/Uniform2754HighEndpointCensusRow.lean:90`, so the open input is the census bound, checklist 2.1.6), that `W5Upper.cpp` (private repository, branch bramcohen/w5-census) implements the Lean fold, and that the cell selection
equals the Lean `proj`.

### Ring-layer parameters: opened for analysis (Bram, 23 December)

Bram: looking at modifications of the ring-layer parameters is reasonable alongside the
hypertree trades, but it "should involve a thorough analysis of how it could be tweaked
and whether that would increase/decrease the signature time, signature size, and
verification time and then working out which is the positive gradient against the
hypertree tradeoffs".

The design principle behind it (Bram): the ring layer is intuitively more secure than
the alternative few-time signature design, so the improvement should come from taking
that extra security, making the ring layer a bit smaller, and handing the rest over
elsewhere so the hypertrees shrink as well.

Where today's numbers stand against that: they do not yet show it being cashed. On the
wire our few-time signature is the same size as the leader's (−1.13 bits of fields,
+0.026 net); the proved per-query floor `c` is 977,099 μG against their 948,148, i.e.
ours is charged slightly more, not less; and the byte we gain comes entirely from
hypertree changes. So either the extra security is real and the proof does not capture
it, or it is captured in terms (the pooled 22,400 and linear 40,000 against their larger
excesses) that have not been put through a common bound. That comparison is the first
question of the analysis below.

Plan, in the four-stage order (nothing here is started in Lean):

1. **Inventory** (lead's agent, running): every ring-layer parameter with where it is
   defined and which of size, signing work, verification work and security it feeds;
   every existing estimator and what it takes as input; every past parameter study and
   its stated conclusion. Output `lead-build/ringknobs/INVENTORY.md` (not in any repository; local to the lead's build machine).
   **Done** (`lead-build/ringknobs/INVENTORY.md` (not in any repository; local to the lead's build machine); about 60 of 476 notes opened, scripts
   classified from docstrings, not run): 36 parameters, 42 estimators, 22 past studies,
   14 gaps. What it shows:
   - *Studied and with an estimator:* block caps and sums, rank weights, middle order,
     flare levels, `K` and `T`, nonce counts, owner matched bits and list caps.
   - *Never studied for the 2,753 design (as of the inventory):* the ring modulus 2049 and why it was
     chosen, the step multiplier, the number of blocks and total directions (every
     comparison keeps 46), block length, the width set 16/32/64, the rank radices, the
     alias count 29, the salt length, the node radix, the load cut 28.
   - *The main gap:* **no estimator takes block shapes, modulus or block count and
     returns a ledger-level price.** The μG scripts take only `K`; every shape study
     uses a restricted two-target diagnostic and says its gains are not ledger credit.
   - *No measured times:* signing and verification exist only as call-count bounds and a
     static cycle estimate.
   - Most informative past studies: `GUARD_TRADE.md` with `DECISION.md` (private repository) (Uniform12
     chosen over Split13; each guard cap unit costs 2,049 build calls);
     `Uniform2754.md` (private repository) with `Uniform2754Prices.md` (private repository), `Uniform2754Cost.md` (private repository), `Wire2754.md` (private repository)
     (the one study carrying a ring knob, `K`, through wire, signing and price together:
     at `K = 4321` the reserve was 1,628 calls and the pooled room 1,243.93 or
     1,857.77 μG); `golf/LEADER2.md` (private repository) (power-of-two ring worse than prime width, on the
     earlier construction).
   **Knob sweep on the existing estimators (lead, local agent;
   `lead-build/ringknobs/sweep/REPORT.md` (not in any repository; local to the lead's build machine); 87 one-step neighbours of the 2,754
   Uniform12 baseline; every baseline that could be run reproduced).** The security
   columns are the restricted two-target diagnostics (D1 retained prefix, D2 two-target
   joint), which their own notes say are not ledger credit; by the rule above they are
   weak evidence about truth and none about proof.
   - *No cap or sum step moves the wire at all.* Wire moves only with `K` (0.01 bits per
     29), nonce counts (0.13 to 0.32 bits each), salt or matched bits (1 bit each), node
     radix, or removing a block (512 bits, for 9 to 13 bits of diagnostic loss).
   - *The diagnostics disagree with each other on sums.* Lowering a block sum by one
     saves a verify call and improves the 20-helper joint diagnostic (+0.09 to +0.16
     bits) while worsening the one-helper diagnostic (−0.28 to −0.44). No single step
     improves every diagnostic column without a verify call, and the baseline has none
     to spare.
   - *Raising caps costs signing:* +42 to +674 calls for the first units, 2,049 per unit
     once the ring is full.
   - *Modulus:* 2039 to 2053 moves the joint diagnostic by under 0.003 bits; 4097 gives
     +0.29, 1025 gives −0.49; even moduli fail. Build cost is about 370 calls per unit
     of modulus. Run on a copy with the literal replaced, unvalidated away from 2049.
   - *`K` 4379 → 4350:* −0.0104 wire bits, signing reserve −932, pooled room +142 to
     +150 μG (the one ledger-level figure in the sweep).
   - Could not be swept: block count with its digest layout, the width set beyond build
     cost, anything needing the missing `J9Data92` load weights.
   - Reconciled (W2, exact integer replay on the 2,753 design, base 22,023.993477 bits):
     radix 130 in the hypertrees only, with the four count tables recomputed, saves
     **1.293** bits (worst case); radix 130 in every regular node including the few-time
     signature saves **1.868**; freezing the count tables as the wire script does gives
     1.913. The difference is scope (which of the 168 regular nodes change), not tree
     shape. The radix table above is the hypertree-only figure.
   So within reach of today's tools the ring layer has **no single-step move that is
   clearly positive**; the trade that exists is block sums against verify calls, and the
   diagnostics cannot decide its sign. That is the question for the truth estimate.
   **Scope note (Bram, 22 December): "The block geometry of the few time signature has
   actually been optimized a lot."** The sweep agrees: no block cap or sum step moves the
   wire and none is clearly positive. So block shapes are taken as settled, and the
   search for an updated construction is confined to the couplings that were iterated
   least: the node radix (hypertree only, or every regular node), the digest constants,
   nonce counts, salt and matched bits, and how much of the ring layer's true surplus is
   handed to the hypertree side.
2. **Sensitivities** (W2): for each ring-layer knob, the recomputed effect of one step
   on wire bits, signing compressions and cycles, verify calls and cycles, and the
   security price (pool μG, `c`), as rows on the same constraint sheet as the hypertree
   knobs, with which ones are estimated and how.
3. **Gradient**: pair each ring-layer step that gains security with the cheapest
   hypertree step that pays for it in the limit it consumes, and rank the pairs.
4. Only then a decision, and only then proofs.

### Phase two, first screen: what the room can buy in `deep` (W2, 23 December)

From archived model values (floating, one-sided); the physical proofs behind the coarse
forms are open. Room: 584.63 μG, or about 675.5 with candidate B.

| coarsening | price | replaces |
|---|---|---|
| Dual endpoint table in place of the exact fold | 170.71 μG | a proof that the Scout numerators cover the Lean fold; the 599 Dual modules already exist |
| `shortFine` / `short` / `other`: one quote per date, the date's maximum, repeated across endpoints | 337.22 μG (240.22 + 0.003 + 97.00) | about 3,400 individual numbers that have never been produced; `other` then needs one sum-over-classes lemma per date |
| the same, grouped by width as well | 159.85 μG | same, with a slightly finer table |
| Dual with a 5-load-bin dyadic envelope | 476.55 μG in place of 187.21 | most of the 599 per-row modules; unproved |
| probability ≤ 1 for the short terms | fails by orders of magnitude | n/a |

**Correction when filed (`Uniform2753ProofTrades.md` (private repository, branch bramcohen/w2-reduction), `uniform2753_coarse_screen.py` (private repository, branch bramcohen/w2-reduction),
`cc6d0bba4` (private repository, branch bramcohen/w2-reduction)): the room is smaller than it looked.** The 584.63 μG is measured against
the 2,753 quote; the batched lower targets that the Lean actually proves already spend
336.21 μG of it. So (all at deep 1,011.982, `reserve2753`, `src/Uniform2753Budget.lean:13`; `batchedDeep` is one μG higher):

| | without B | with B (+90.92) |
|---|---|---|
| room against the quote | 584.63 | 675.55 |
| after the batched targets | 248.42 (247.42 at deep 1,012.982, `batchedRoom`) | 339.35 (338.35) |
| after Dual (170.71) and the width-grouped short terms (159.85) | **−82.14** (−83.14 at deep 1,012.982) | **+8.78** (+7.78) |

Where the 336.21 goes, by line (Amine, literals read from main, sums exact):

| price | quote for 2,753 | batched target on main | difference |
|---|---|---|---|
| three | 1,870.230649 | 1,870.230649 | 0 |
| complete | 376.549258 | 376.549258 | 0 |
| incomplete (gap) | 482 | 508.13 | +26.13 |
| late | 829.896244 | 1,144 | **+314.10** |
| retained: warm | 958.608 | 951.624 | −6.98 |
| retained: terminal | 114.622011 | 117.578906 | +2.96 |
| total | 4,641.228162 | 4,977.434813 | +336.206651 |

So nearly all of it is one line: the batched `late` cap of 1,144 against 829.9 in the
quote. **It is cost, not headroom (W2, source audit of the late assembly branch
`w6-late-assembly` `375d6f7b` (on branch bramcohen/w6-late-assembly, not on main)):** the weighted late route sums `weightedDirectClosed`
723,609,753 + `weightedProjection` 89,609,654 + `weightedIncompleteClosed` 384,789,314 =
1,198,008,721 ticks = 1,142.510 μG, and `weightedLateAt` requires that sum under the
cap. Headroom in 1,144 is 1.49 μG; `Batched:25` is only a legacy floor. So the weighted
late route costs 312.6 μG more than the legacy factored quote of 829.9. That is a
phase-two trade already made: room spent for a route that closes.

Integration item for `retained` (W2, source audit of W7's branch at `a1187563`): that
branch's `warmRetained` closes at warm = 958.920, and its own copy of the batched targets
is set to 958.920 to match, while main's batched target is 951.624. So merging the
retained proof into main needs the warm target raised by 7.296 μG and the batched total
and reserve re-proved; the 247.42 μG reserve covers it for the 6,237.84 pool of `pooledBoth` only: at warm 958.920 the `cap2` of the top on `main` (4,980) fails by 4.73 (checklist 2.1.7, 2.4.2; 24 Dec). The lead's `w7mid` build lane is
compiling that branch as it stands, so a green lane there does not mean it fits main's
targets.

Before any overlap between these charges is credited. So candidate B is not optional if
`deep` goes the coarse way, and the coarse route for `deep` then uses essentially all of
the room, leaving nothing for coarsening the block tables. Phase two needs a ranking
across all six prices before anything is spent.

Candidate B in Lean terms (Amine, reading): `Q2` enters only `copies`, the carry and
layout types (`Fin 16773`) and the acceptance literal; it is not in the ticket, route,
ranks or mask mass. The three scaling theorems go through with
`scale = 4379·Q/(4002·16773)` provided copies and acceptance move together; the old
price proofs stay valid at the old `Q2`. To redo: the types and cardinality equalities,
the limb check, `countLive`. The division back to the old ledger needs
`scale ≥ about 1.0024`; at `Q = 16699` the scale is 1.0894, so it holds.

### Phase two, six-price screen: hold the room (W2, 23 December)

`Uniform2753SixPrices.md` (private repository, branch bramcohen/w2-reduction) and `uniform2753_six_prices.py` (private repository, branch bramcohen/w2-reduction) at `01cb79de5`. Source audit
only: no builds, check hours unknown, sizes are visible source closures before staging
(the "missing" column counts unresolved, mostly generated, modules), so they cannot be
added or read as proof size.

| price | proved or booked, μG | entry point | visible closure, MiB | exclusive to this price, MiB | unresolved modules |
|---|---|---|---|---|---|
| three | 1,870.23 | `ChainThreeGrid` | 19.3 | 0.92 | 328 |
| complete | 376.55 | `CompleteInvoice` | 15.4 | 0.01 | 313 |
| incomplete | 508.13 | `IncompleteD1CellCheck` (`checkedInvoice`, `src/Uniform2754IncompleteD1CellCheck.lean:52`) | 20.4 | 2.83 | 448 |
| late | 1,144 (1,142.51 used) | `ChainLateProofDpWeightedFinal` (on the public branch bramcohen/w6-late-assembly, not on main) | 27.9 | 5.45 | 628 |
| retained | 1,069.33 booked; the warm proof closes 7.296 above the booked warm, terminal unproved (checklist 2.1.2) | `ChainWarmProofCompleteWarm` (not on main) | 22.6 | 2.51 | 458 |
| deep | 1,012.982 (booked, not proved; lowest literal on main 1,361, `repriced`, conditional) | `OrderedDeepAccounts` (not on main; on `bramcohen/w5-owner-followups`) | 11.0 | 0.43 | 38 |

Coarsenings tested (25 load ceilings grouped into 13 contiguous bands, cheapest grouping
by dynamic programming): incomplete +5.76 μG, three +85.13, complete +12.02; deep's Dual
endpoint +170.71; late already on its coarser route. **For none of them is a reduction
in proof size or check time established**: grouping the ceilings does not by itself
discharge any cell proof, and the modules that would disappear are not identified.

`late` on main, by reading (Amine): the proof is built to establish 1,198,008,721 ticks
against the cap 1,199,570,944, which is exactly `1144·2^20`, a booked round number
(history: 852 μG, then 1,144 on 21 December when the direct and incomplete targets were
corrected from 709,744,959 and 94,032,139 to 723,609,753 and 384,789,314). On main the
three pieces are conditional: `weightedDirect` on per-load premises its own comment
calls "upper-bound targets, not evidence for the recurrence"; the incomplete piece by
one series premise (O5: ingredients committed, glue unwritten on main, written on a public branch; checklist 2.1.1); none discharged on main, and the closing theorems
have no users. Two generated modules they import (`…DpSharedRows`, `…DpDirectFees`) are
not in `src/` on main though listed in the lakefile (generated; `…DpSharedRows` only partly pinned, not its 50 plan modules, and `…DpDirectFees` has no output manifest, checklist 2.1.1 O1, O2; the
known local-staging arrangement). Whether the late assembly branch discharges the
premises is what the `lateclose` build lane is for.

On the late assembly branch (`375d6f7b` (on branch bramcohen/w6-late-assembly, not on main), Amine, reading only): loads 3 to 6 of the direct
piece are supplied (twelve cases closing on named total theorems); the incomplete piece
uses the series route, whose suppliers are theorems over generated modules committed in
`src` (no `sorry`); the projected term is from a generated module. The one premise with
no supplier in git is the direct census for loads 7 to 28, `Complete.highLoads`, from
`Uniform2754ChainLateProofSatHighLoads`, which is not in that commit; it is at the branch tip `abba8a4bd` (checked 24 Dec), not on main. That module is
generated (`generators/sat/full.py` (not found, to be traced), 22 per-load fee modules) and is staged in the lead's
`lateclose` lane, so the lane resolves it; **the late price is closed only if that lane
builds it**, and a fresh clone cannot. Lane status (superseded): the 22 Dec isolated build was not sound, 3 modules failed;
checklist 2.1.1.

What the 312.6 μG spent on `late` bought: the weighted route shares checked rate
matrices across the direct census, projected rows and incomplete series, in place of 66
row-price comparisons plus a pooled residual bound on the legacy route. Net size
difference unknown.

First measurement (lead): the incomplete (D1) grouping would save nothing in bytes. The
obligations it replaces are `CellCheck` witnesses (2,016 cells at loads 4 to 28 per `checkedInvoice`; the 4 to 19 of the grouping unreconciled, checklist 2.1.5), and on main only
three files mention `CellCheck` or `AnchoredCell` (6 KB in all), with no witness family
in the staged or excluded trees: those witnesses have not been written. So the grouping
is a choice about what to prove next (one uniform inequality per band, open, against
per-cell witnesses, absent), not a size saving.

**Ruling: hold the 248.42 μG (339.35 with B), at the 2,753 point against the `pooledBoth` pool.** (`batchedRoom` proves 247.42; the top on `main` is 225.23 over its 5,765.19 pool; docs/TOP_OF_CHAIN.md section 4.) Nothing is spent until a coarsening
comes with a measured before-and-after closure. First candidate to measure: the
incomplete (D1) grouping, the cheapest at 5.76 μG.

### `Comparison` on main: where it is assumed and where it is built (Amine, 23 December, reading only)

`External.Strong2754.Comparison` (`Uniform2754FinalAveraged.lean:37-42`) has three
fields: `main` (strong keys), `rare` (usable, not strong, with the retry term), `other`
(the rest; `amount ≤ 1`).

- **Assumed** and passed to `underAverage`: `fundedAverage`, `fundedDetailed`, and the
  forwarders `funded21`, `fundedSlips21`.
- **Built, generic:** reductions that keep five conditions (decomp, debit, main, rare,
  other): `comparison_of_physical`, `comparison_of_index`, the `Outer*` and
  `OuterMeter*` constructors, `netCompare`.
- **Built from a physical environment:** `calibrated` and `calibratedKept` discharge
  `main` and `rare` from `Fresh.Environment` or `Fresh.Kept.Environment` for every key,
  plus a debit condition.
- **Built with only `other` left:** `physicalNet` in `FinalPhysicalNet21` and in
  `FinalKept21`. The cost is moved into the gap: `gap_le_used` and `mean_gap_le` need
  the environment for every key in the support and a budget `E rest ≤ (Q−2)·roomLeft`,
  giving `E gap ≤ (Q−2)·perAction`.
- **Final theorems that use those and then `underAverage`**, with `other` discharged by
  `probEvent_le_one`: `fundedOccurrence21` (two versions), `fundedFlexible21`,
  `fundedInstalled21`, `fundedRun21` (with `fundedAverage` and `fundedDetailed`, seven callers; `PhysicalNet21` holds `physicalNet`, not a caller; checklist 2.4.2). Their remaining
  premises are the pool, early, complete, late, correction, environment, top and forest
  inputs.

So on main the `Comparison` input of the join is discharged (`physicalNet`; checklist 2.4.2, 24 Dec) and `loss` is reduced to **a
`Fresh.Environment` (or kept variant) for every key, and a record family**: that is
where the physical content of the paper reduction has to land. Not yet read: the
definitions of `Fresh.Environment`, `Fresh.Kept.Environment` and `retainedRecords`.
`forestBound` is a separate route that does not go through `underAverage`.

**The environment, read (Amine, same day).** `Fresh.Environment` and
`Fresh.Kept.Environment` have the same fields: two pieces of data (a nonnegative payout
weight `g`; an extra fee slack `other`) and six propositions (`g ≥ 0`; `0 ≤ b`; the
coin-averaged amount is covered by the `g` average up to `raw`; `g ≤` the real win
indicator of the record; the average of `other` is at most `b`; the record fee is at
most the direct debit plus `other`). `retainedRecords` is a definition with no proof
content. Main already proves most of it: `Fresh.Kept.ready` builds the environment with
`b = 0`, `other = 0` and proves three propositions; `Fresh.Kept.measured` proves two
more; `Fresh.Kept.supply` builds the record from an `Execution`.

**So the unproved inputs behind `loss` (the environment; `Comparison` itself is discharged) are exactly:**
1. an `Execution` (secret key, oracle, keep, with `valid` and `compare`);
2. three equations `hs`, `ho`, `hk` tying the record to the secret key, the oracle and
   the keep (since 24 Dec required only on the support, `3c5b91943`);
3. `Slots.Receipts` (defined at `Uniform2754TransportBottomDriverOuterPhysicalReceipts.lean:33`, constructed nowhere; docs/TOP_OF_CHAIN.md).

`Kept.Evidence` (`FinalReceipts21:47`) packages these. No concrete `Slots`, `Execution`
or `Evidence` instance was found on main. Final theorems by explicit premises:
`fundedOccurrence21` (Kept) 13, with the whole environment as one premise;
`fundedRun21` 17 and `fundedInstalled21` 20, which take `Evidence` in its place. **The
Lean skeleton's security leaf should be rebased onto `fundedRun21`**, whose premises
are the price data, `Evidence` per usable key, and the top step (per-key form superseded 24 Dec by a global comparison averaged over keys; checklist 2.4.2).

*Correction (W2):* `fundedRun21` is a template, not a drop-in leaf. Its price block
(`FinalRun21:60-66`) asks for the older `PhysicalSum.Ledger` with low ≤ 4,980,
high ≤ 2,731 and pool ≤ 5,765.19, and the current batched figure 5,990.42 exceeds that
pool by 225.23 μG. So: keep its run and `Evidence` wrapper, and rebase its price block
on the current `pooledBoth` with `underAverage`. That variant is small and is written (UNTESTED) as `fundedRunPooled21`, `fundedGuidePooled21` and `fundedResampledPooled21` on the public branch `bramcohen/amine-s1-RunPooled21`, not on `main` and not yet carried up to the `Messages` level;
it is the Lean skeleton's security leaf (docs/TOP_OF_CHAIN.md, section 4).

**Three mismatches between the paper reduction and these inputs (W2, first pass; open
items for the math stage, not failures).**
1. *The 2^-132 is already spent.* `FinalEager21.experimentBound` spends it on the
   excluded event (some message over the cutoff), not on a missed top selection (R4).
   A second 2^-132 cannot be added, so a top-selection miss has to be shown to give no
   live win, or be covered inside the ideal or the paid loss.
2. *The short signer.* `PhysicalExecution.clear` uses the `2^26` line, so the adopted
   signer fuel of `2^25` (R14a) needs explicit compensation wherever the short signer
   can disagree with the game when `clear` holds.
3. *Pointwise, not in probability.* `Execution.compare` needs `OutsideOK` and
   not-`Certified` at every point, and `Receipts.classified` needs seven single or
   double resampling witnesses and covers at every point. The paper's lemma 20 gives an
   unconditional probability, which does not imply either.

**The join for the reduction side, filed (W2, `Uniform2753KeptJoin.md` (private repository, branch bramcohen/w2-reduction), `b95d94b02`;
source audit of `dd389224` (not found, to be traced); a mapping, not a proof of the missing instances).** Each of
the thirty paper lemmas and R14a is mapped to the premise it has to discharge:

| disposition | paper lemmas |
|---|---|
| already internal on main (no new work once data and evidence are supplied) | 22 visible transport, 23 fixed horizon, 24 mixed row, 26 schedule interface, 27 blend, 29 close average, 30 conclusion; 25 once the current `Fits` and `gain` are passed |
| optional, omit | 28 projected interface (the old reverse projection does not give the forward inequality) |
| outer run, prior and ideal | 1 domain, 2 eager, 4 miss (no second 2^-132), 5 partition, 12 raw packets (bias factor is already applied; do not multiply again), 20 average reward (must be refactored per key and pointwise; superseded 24 Dec by the global comparison, checklist 2.4.2) |
| `Forest` and key laws | 6 seven laws (needs the four row families; seven probability bounds alone do not construct `Forest`), 8 actual masks |
| `Execution.valid` and `compare` | 3 top schedule, 7 placement, 9 uniqueness, 10 signer, 14 first touch, 14a short prefix, 15 compiler, 19 verifier descent, 21 terminal replay |
| `Receipts` (slots, prefix data, classified, covers) | 11 field release, 13 separation, 16 ordinary slots, 17 multi-call, 18 first discrepancy |

What has to be built, in W2's four items: (1) the parameters and **a total family of
executions for every key** (the final theorem quantifies over all keys; only `Evidence`
is restricted to usable ones); (2) `valid` for each kept winning table and `compare` for
every coupled pair of tables; (3) seed, data and keep with the three equalities, which
can be made reflexive by defining the execution from the same records; (4) the receipts:
a baseline law, slots, seven single or double charges per action, and pointwise coverage.

Recurring warning in the map: several paper lemmas are stated as marginal or
unconditional probabilities where the Lean interface needs pointwise statements or
explicit resampling maps (11, 16, 18, 20). Those are restatements to do at the math
stage. First concrete tests named by W2: that the intended service is compatible with
`LocalMatches` and `clear`, and that a per-key baseline (per-key superseded 24 Dec, checklist 2.4.2) with predictable slots can be
constructed.

**Rulings on the three mismatches (W2 proposals, adopted by the lead, 23 December).**
1. *Top-selection miss:* relax the outer bridge only. `FinalOuter.pay_limit` already
   bounds everything after the fixed losses by `(Q−2)·2^-127`, so the fixed-loss
   allowance can be generalized from `2^-132` to anything up to `2·2^-127 = 64·2^-132`
   in `horizon`, `mixed_horizon` and `underAverage`. Two distinct `2^-132` losses fit. (Landed on main at `79a57d612`, checklist 2.2.1.)
   The miss is then proved on its actual law.
2. *Signer fuel stays `2^25`.* Reverting to `2^26` adds 8.39 B projected cycles and puts
   signing 1.20 B over the cap, so it is not available. The short `failAt` and `clear` are to be
   substituted in four modules (not done; checklist 2.2.4) (`OuterOnce`, `OuterLift`, `PhysicalCancellation`,
   `PhysicalExecution`); `FinalRetry.lower` at `2^25` gives the same `≤ 2^-272`; the game
   horizon stays `2^26` with a shared-prefix alignment to prove.
3. *Lemma 20:* keep `compare` pointwise after `keep`. For the reward, the cleaner route:
   redefine `amount` on usable keys as the raw average of the kept award (so `rawLaw`
   holds with `raw = 0` and `b = 0`), and move the one global statement
   `E observedWin ≤ E amount + δ`, `δ ≤ q(17·2^-256 + 3·2^-272)`, to the top bridge
   before the blend. **Then no receipt classification is required**, provided that
   global statement is proved for the actual award. Preferred if it can be proved;
   the receipts route is the fallback. Decided 24 Dec: the global comparison (checklist 2.4.2).

**First compatibility test: no drop-in service (W2).** The existing kept-run service is
the 2,754 one, literally: `ImagesKeptBytes.size` is 2754, `ImagesKeptProgram.sign` uses
`2^26`, the gates use the present `Family.test` and `skipOK`, the signer's first step
returns the exact owner retry, and the sums are 435/396/435/396 against the adopted
436/396/434/397. `LocalMatches` is stated for all contexts and answers and is not
implied by a cheaper averaged search. So the shell and gates have to be re-instantiated
for the 2,753 design before compatibility can be asserted: this is the size of the
"candidate" work on the Lean side, and it is a re-instantiation of existing modules,
not new theory. Second test: a predictable prefix is possible, from a chronological
padded simulator with first-only ownership; classification is a separate question.

**Lemma 20 on the cleaner route: the obstruction, stated (W2; open).** The kept award is
`1[actual dispatch win ∧ keep]`, not the paper's `Z`. If the unrestricted dispatch win
has the observed law, the global gap is exactly **`Pr[usable ∧ win ∧ ¬keep]`**: the
chance of a real win that `keep` throws away. The largest admissible `keep` rejects a
winning tuple when *some* compatible decomposition and *some* coupled witness violates
`valid` or `compare`, so what must be bounded is the probability of an existential
projection. Neither an average over sampled tables and tapes nor the old bound on `Z`
bounds that. Constraint on any fix: protected and hidden events stay paid inside the
retained proof; only genuine residual exceptions may be removed by `keep`. W2 is writing
the precise criterion. This is now the sharpest open math item on the reduction side.
(`Uniform2753KeptA.md` (private repository, branch bramcohen/w2-reduction) at `e4449f60c` files the compatibility test in full.)

*Filed (W2, `Uniform2753KeptGlobal.md` (private repository, branch bramcohen/w2-reduction), `e58883c40`).* Verdict: the mean bridge works
algebraically; the existing lemma 20 does not prove its physical premise. The required
inequality is one unconditional statement, `E O ≤ E A + δ` with
`δ ≤ q(17·2^-256 + 3·2^-272)`, where `A` is the kept-award probability on usable keys.
With it, `rawLaw` is reflexive, the loss comes from `gap_le_used` at zero as `q·2^-272`
(not from `mean_gap_le`, which already spends the whole per-action allowance), and `δ`
goes inside the bias factor before `mixed_horizon`.

**Exact criterion.** With `B` the event "some decomposition and some coupled witness
violates `valid` or `compare`", `keep = ¬B` is the best admissible choice, and the least
possible shortfall is `E[1_U·(O − Pr[P])] + E[1_U·Pr[P ∧ B]]`. If the first term
vanishes by exact disintegration, the second is necessary and sufficient. A sufficient
physical proof: couple observed wins to unrestricted dispatch wins, find a raw
exceptional event `X ⊇ P ∧ B` for every comparison, and bound its mass; **a
deterministic extraction from each violating witness to the same raw trace's first
exceptional slot would do. None has been exhibited.** A counterexample shows the
sampled-to-projected inference fails in general: one violating tape per raw win makes
the projected bad mass 1 while a sampled tape sees it with probability `1/N`.

What survives of the paper lemmas on this route: 11 (release control for the actual
coupling), 16 (the residual event estimate, now on the raw law, without seven resampling
witnesses), 18 (pointwise first discrepancy for every comparison on a kept win), 19
(verifier descent). Ordinary protected events stay inside the retained proof.

*Also filed.* `Uniform2753KeptB.md` (private repository, branch bramcohen/w2-reduction) (`171333036`): the fallback receipts route written
out, with explicit release, single and double, first-discrepancy and cover statements
and the implications still outstanding. `Uniform2753KeptC.md` (private repository, branch bramcohen/w2-reduction) (`329b37afd`): the
top-selection miss. `replayInstallation` accepts any nonnegative reward, so use
`L = 1[¬excluded ∧ top selected]·withKey` before installation, pay both exceptional
events on the original law, and replace `ideal` by `ideal(L)`; `pay_limit` leaves 64
units of `2^-132` and two are spent. Still required: identifying the actual shortage
event for the new layout.

**The 17 premises of `fundedRun21`, by supplier on main (Amine, reading only).** None
has a hypothesis-free supplier. Five need none (three are arithmetic on free prices,
two are parameters of the claim). The rest: `prior`, `matchKeys` (structural, not
traced); `trees` (suppliers exist for specific `g` only; not checked that it is the
theorem's `g`); `high`, the cost data and its certificate, and the three residual
bounds (numeric, no supplier found; these are the price block being replaced);
`receipts` (no concrete instance); `okRun` (not traced); `ideal` (no supplier found).
`Receipts` in words: the win weight is split into a clean part plus per-slot charges,
each a single or double guess of one answer, with the split holding at every run.

**A better leaf: `fundedResampled21` (Amine, reading only).** `Uniform2754FinalFixed21.lean:83-110`
fixes `g := fails exactCut (domainOpen z opponent)` and `lower := pure`, proves
`matchKeys` and the prior step, gets `trees` from `Family.forest` (which needs only an
`OpenSpace` for the run domain, supplied by `domainOpen`), and gets the ideal comparison
from `refreshedMean` (proved). So **`prior`, `matchKeys`, `trees` and `ideal` are no
longer premises**. What it still takes: the distribution, basis and dispatch (data); the
`Execution`; the price block (to be replaced by the current pooled ledger); `receipts`;
`okRun`.

`okRun` is `LocalMatches` (`ImagesKeptLazy:106-113`): for every context and cached
answer, the service run makes no more calls than the model search, and the model's
retry flag equals the retry flag of the table evaluated on the service run. **It has no
producer on main**: only assumed, as a property of the concrete service.

So the unproved inputs of the security leaf (amended 24 Dec) are **three**: an
`Execution` with a keep meaning a real win (trivially inhabited otherwise), the global comparison (decided 24 Dec in place of the receipts),
and `LocalMatches` for the re-instantiated 2,753 service; plus the six prices and the wrapper premises of checklist 2.4.2 / TOP_OF_CHAIN section 8.

*Refinement to the lemma 20 criterion (W2, `83d5b1264` (private repository, branch bramcohen/w2-reduction)).* `OuterFrames.combined` allows
any raw row through an unsupported decomposition, which would force extraction on pairs
that never occur. Define `keep := goodSupport ∧ K(combined)` and require the keep
equation only on the support where `measured` needs cover; off support, `valid` and
`compare` are vacuous. This narrows `B` to supported decompositions at no probabilistic
cost.

*Extraction, progress by case (W2; math stage, source-level argument, not built).*
- **`OutsideOK` fails: localizes.** On support the frame decodes (`OuterLift.decoded`),
  the selected network is fixed to the applied table (`MeterDispatch.uniform`), coupled
  panels are identified for every tape (`Coupled.preserved`, `assignment_same`), and the
  tape drops out of the signatures (`ServicePrefix.issued`). So a failure is a real
  prefix event of the winning table's own trace (`ServiceReplay.play_next`).
- **`Valid` fails: no slot.** It is a global invariant (the low condition is over all
  messages), so it has to be proved outright for the service, not charged.
- **`Certified` holds: the hard case.** `BottomDriverAuthentic.Produced` gives some
  recognition time, possibly later than the read; that is not a causal prefix witness.
  Needed: either that final monotone disclosure suffices for the descent, or a stronger
  timing lemma. **Open.**

*Route for the hard case, and leaf compatibility (W2, proposed; not yet written out).*
Strengthen `Certified` by including `alive = 1` (already a hypothesis of
`ServiceFinish.certify`), then adapt the proof of `Authentic.authentic` to **retain the
`first_answer` index**, which gives causal recognition at that first read in place of an
existential `Produced`. `fundedResampled21` is structurally compatible with the
top-selection miss: generalize `liveValue` and `liveTrial` together to exclude
"excluded or miss", test the miss on the final installed table, and replay the same
chain of mean lemmas (`rawTrial_mean` → `packetTrial_mean` → `canonicalMean` →
`refreshedMean`); no change to the prior, key match, forest or renewal. Caveat:
`refreshedMean` is unconditional and does not by itself give the usable-key
disintegration, so the first term of the lemma 20 shortfall still needs its own
argument.

*Filed: `Uniform2753KeptExtraction.md` (private repository, branch bramcohen/w2-reduction) (`25179e7b5`).* The three cases, the support
restriction, the causal certificate refinement, the port of `refreshedMean`, and the
criterion for `δ₀`. Stated limits: `Valid` cannot come from a raw slot in general;
`OutsideOK` identifies a real prefix but pricing it still needs routing and signature
alignment; `Certified` needs the physical descent, including verifier steps that were
not selected; no concrete dispatch law has been identified that makes `δ₀ = 0`.

*Simplification that removes the disintegration (W2).* Set `A(k) = 1` on unusable keys
(the net comparison only needs `≤ 1` there). Then any unrestricted global law
`E O ≤ E Pr[P] + δ₀` over **all** keys suffices, since
`E Pr[P] ≤ E A + Pr[U ∧ P ∧ ¬K]`. No usable-weighted equality is required. What remains
is the physical dispatch on usable keys.

*Where the price block becomes `Fits` and gain (Amine, reading only).* Entirely inside
`fundedRun21` (`FinalRun21:75-82` and `:98`); `fundedGuide21` and `fundedResampled21`
only forward it. Smallest adaptation: variants of the three theorems taking
`(room) (fit : Fits room) (ok : 0 ≤ room + Draw2754.gain)` in place of the ten price
premises, deleting those lines. `pooledBoth` and `allPagesFit` both return
`Ledger2754.Fits` and `Draw2754.gain` (`ChainDetailedLedger:54`, `SmallPanelComplete:56`; read 24 Dec).
Checked by reading (Amine): they are the same `Fits` and the same gain, and
`allPagesFit` has no hypothesis beyond `Screened lo hi`, `hi ≤ 2732.58277` and
`lo + hi ≤ 6237.8397285`. So the variant takes `(lo hi) (screened : Screened lo hi)`
with those two caps, gets `room`, `fit`, `ok` from `allPagesFit`, and passes them to
`underAverage`; the old caps, the `replayFits` call and the closing arithmetic
disappear. `Screened` (the six prices) is still consumed. Amine has written this
variant as one file on `bramcohen/amine-s1-RunPooled21` (`Uniform2754FinalRunPooled21.lean`, UNTESTED, not on `main`); the lead builds it.

**Interface defect found in `Valid.consistent` on main (W2, source audit of `dd389224` (not found, to be traced);
repaired on main 24 Dec at `ed8ba760c`, checklist 2.2.2).** `Resolver:23` demands `oracle W q = W[addr q]` for
**every** one-block query, and message queries are one-block queries
(`Alias29ColumnMessage.msg = mkQuery 1`; `Alias29Query:65`). But
`PhysicalObserved.rebuild` puts the row `u` at the message frames, and
`PhysicalRaw.rawAverage` draws the table `W` and the row `u` independently. So a kept
winning tuple would need `W` and `u` to agree on all message frames: probability at most
`2^-256` even for one frame. As stated, then, `valid` can hold only on a negligible set,
`keep` would reject essentially every win, and the kept route would bound nothing
useful. The support restriction does not repair it. Repair direction: localize
`Consistent` to the menu addresses actually selected, and preserve the exterior through
`OutsideOK`. This concerns the kept-run interface on main as it stands (so the 2,754
theorems that take an `Execution` as a hypothesis too: they are sound, but the
hypothesis was satisfiable, trivially (`keep := fun _ => False`), but before the 24 Dec patch only by a near-trivial keep); it is exactly the kind of thing the join
exercise was meant to find before Lean was written against it.

*Minimal repair proposed (W2, source-level; not built when proposed).* `Network.Valid.consistent`
need only cover queries `q` for which some `p` is seen and `q` lies in the selected
region of that `p`'s layout. Specialize `Passed` on the service path; `seen_same`, the
row lemmas and `patch_mask` on `Coupled` transport this inside the coupled table; the
only two uses of full consistency are one rewrite in `answered` and one in `on_menu`,
which take the fixed-query form; `OutsideOK` handles the other fresh reads. The generic
`Resolver` and `Installed` keep their stronger premise. Scope: a definition change and
its users on the service path. Since written as a five-module patch, landed on main 24 Dec at `ed8ba760c` (two-proof repair; pins restricted at `3c5b91943`; checklist 2.2.2); before that the
kept-run interface on main was **instantiable only with a `keep` that rejects essentially every win**, the trivial form of TOP_OF_CHAIN section 3.

*Certificate case written (`Uniform2753Certified.md` (private repository, branch bramcohen/w2-reduction), `8e0ca3076`).* Strengthened
conclusion, first-read proof and extraction map. Recognition stays relative to the
coupled table; the transport to the winning table and the verifier descent still need
physical invariants.

*Transport to the winning table: a paper solution (W2, being written up).* Do not
transport the `Recognized` predicate. Transport `alive` and `Delivered` from the coupled
table to the winning one, then rerun `certify` and the causal `authentic` directly
there. Same panels (`local_equiv`) give the same snapshots; `atQuery` is unchanged by
`patch_safe`, `untouched` and `replay_data` as in `kept_data` for `MatchSlots`, plus
equality of the original labels; pinned outputs are chosen coordinates
(`saved_chosen`) except one, handled by `MatchSlots.leaf`; `menus_same` then carries
the patch across. If the write-up holds, the transport half of the certificate case is
done on paper and the verifier descent is what remains.
Written up: `Uniform2753CertifiedTransport.md` (private repository, branch bramcohen/w2-reduction) (`9b60cf3c3`). The alarm stays at the
coupled table; `wired`, `runs`, `projects` and `Grow` give the terminal log split as in
`Aftermath.disjoin`. **Three physical cases are left in the descent:** the decoder
returns none yet the signature is accepted; the submitted ticket is uncovered; or an
issue at the same salt with a different response (including none). W2 is checking these
against the concrete verifier and grant definitions.
Simplification found on reading the service (W2): `ServiceSignal.inclusive` is the
actual kept path and already branches on `alive = 1` and `quiet` before the terminal
step, but calls `outside` before `quiet`. Moving that call inside the calm branch, and
passing `alive = 1` and the `quiet` witness into `outside`, `terminal` and back through
`compare`, restricts the projected witnesses for free, including for `OutsideOK`; no
change to `Certified` or the generic `clean` is then needed. Caveats: the existing
byte-binding lemmas (`Uniform2753WireBinding.boundGates`, `uniqueBytes`) are partial,
and `KeptCache.Service.check` is an arbitrary callback, so the concrete verifier still
has to be tied in.

*The descent, derived from one invariant (W2; `Uniform2753FirstRows.md` (private repository, branch bramcohen/w2-reduction) `d1f2c36ce`,
`Uniform2753LowerRows.md` (private repository, branch bramcohen/w2-reduction) `a7f8b2767`; conditional, paper).* Define, for row `j`, value
`x` and degree `d`: `Allowed(j, x, d)` = joined at `(45 − j, j + 1)` or some helper
sends `x` at degree at least `d`. It is closed downward in degree and through all pair
calls, so the public set stays inside it if the direct grants do. Rows 0 and 1 follow
with recognition at `h(0)` supplying the half degree (`half_ready`); all 44 lower rows
and the guard follow from the same single release invariant, including the row-45 base
and the two distinct guard witnesses. **What remains is physical and named:** that the
actual grants satisfy the invariant (provenance below row 1), the owner-root
correspondence, and the correspondence with the concrete verifier.

*First shortfall term (`Uniform2753Disintegration.md` (private repository, branch bramcohen/w2-reduction), `594471cce`).* A coupling that
makes it zero under program and tape agreement and placement hypotheses, with a
conditional inactive-block construction; stability of the fixed failures is separate.
New open point from it: the non-frame fallback of `MeterWired.fixed` at empty history
cannot see the independent `r`, yet `secretAt(sk, m)` must project to `r(m)`; needs a
lemma for the relevant kept prefixes or a routing change.

### The security leaf for 2,753: one conditional theorem (W2, 23 December)

`docs/SECURITY_LEAF.md` (copy of W2's `Uniform2753SecurityLeaf.md` (private repository, branch bramcohen/w2-reduction) at `ff59e753a`) is
now the math-stage record for the reduction; it replaces the separate Kept notes. A
conditional paper theorem, not a port. Template: main `dd389224` (not found, to be traced) with the consistency
repair, now on main at `ed8ba760c`, pins restricted at `3c5b91943` (checklist 2.2.2).

**Statement.** For the 2,753-byte service, a player of the matching size and
`3 ≤ Q`, `Q − 2 ≤ 2^127`: if the six groups of premises below hold (group 6, changed stopped and schedule transport, has no row here; checklist 2.2), then
`Pr[win] ≤ Q·2^-127`.

| # | premise group | paper lemmas | main open obligations |
|---|---|---|---|
| 1 | data and outer transfer: domain, key law, forest, refreshed trial with cutoff and top-miss filters, masked installation bound with fixed loss `F ≤ 2·2^-127` | 1-8, 12-13 | port domain, placements, short bank, the miss implication and the forest; physical mask identification |
| 2 | a total family of executions with `valid` and `compare`, short-prefix `clear`, causal certificate, record identities | 9-11, 14-15, 18-19, 21-22 | recognition at the coupled table forces the predecessor at the winning table (unique offer, carry, byte binding); unselected steps; forced descent |
| 3 | the global comparison `E O ≤ E A + δ`, or receipts per usable key (global adopted 24 Dec; checklist 2.4.2) | 16-20, 29 | the projected event bound, or the per-key classifications, predictable slots and cover |
| 4 | `LocalMatches` for the ported bank | 10, 14a, 15 | port codec, sums, gates, carries, bank, signer, cache and call proofs from the 2,754 service; short success forces the long response |
| 5 | prices: `room`, `Fits room`, `0 ≤ room + gain` | 23-28, 30 | assemble the invoice proofs for one version of the construction (the six prices) |

Proof from the premises uses only theorems on main plus one generalization
(`mixed_horizon` with a fixed loss `F` in place of `2^-132`; on main at `79a57d612`, checklist 2.2.1). The global route must
enter before the schedule split; the receipts route spends the whole per-action
allowance and `δ` is never added to it.

**Size of the re-instantiation for premise group 4 (Dan, computed by script over main's
13,997 modules; token matching, so approximate).** The design constants are
concentrated and hand-written, not generated:

| what changes | modules mentioning it | of which generated |
|---|---|---|
| size 2754 | 4 | 0 |
| the four sums (one definition, `Alt131.lean:29`; literal copies in `Alias29Cycles:97`, `Alias29DpMath:53`, and as immediates in the code images) | 10 with 435, 22 with 396, 6 with both | 1 |
| `16773` | 18 | 0 |
| `skipOK` / `Family.test` | 11 / 1 | 0 |
| `2^26` (fuel and unrelated uses mixed) | 83 | 1 |

202 modules name `Alt131` but only by name. Import closure of `ImagesKeptLazy`: 1,651
modules, 8.13 MiB, including 22 from the excluded tree. So the port is on the order of
tens of hand-written modules to edit and about 1,650 to rebuild, plus the code images,
since the sums appear as immediates there. `2^26` is the diffuse one.

**Verify, shared routines: layout and call sites checked (Dan, computed).** The fixed
addresses are valid and identical in the verify image (`0x80003200` is a register value,
not an address); `build_dp0_only` is called twice in verify with argument sequences
identical to sign, so the tables are the same constants; the eight location lemmas
exist in the form the generic theorems name, but only in the excluded `Alias29Sections`, not on main (checklist 3.4); a checklist of the eight instantiations is
in his `LINKS_VERIFY.md` (private repository, branch danieljperry/uniform2754-d1end). One open point: `leaf_pos`'s second argument is loaded from
offset 104 of a record whose location in the verify image is not traced.
Closed (Dan, computed): the record is `ro`, at the same address in both images, built
by the same four instructions; offset 104 holds 512, 960, 512, 312 for layers 0 to 3,
which is `htDeep`. So verify reads it from the same record as sign, under a hypothesis
`CallVerify.verify` already carries.

**`2^26`, classified (Dan, by syntactic context over the 83 modules).** Game model of
the signer scan (first argument of the tape functions): 48 modules; cycle and
compression arithmetic: 18; machine and image side (fuel, frames, the counter as an
immediate in the sign code): 9; unrelated bounds: 7; unparsed: 15. His reading: by form
there is **no separate game horizon**; `2^26` in the game is the length of the signer's
scan tape, the same quantity as the machine counter, so shortening the scan would move
about 70 modules together, and one certificate closed by `decide`,
`RetryBudget.R^(2^26) ≤ 1/2^389`, tightens when the scan shortens and could stop
holding. This bears on the adopted ruling (signer `2^25`, game line `2^26`, shared-prefix
alignment); put to W2 to reconcile.

**Reconciled (W2; arithmetic rechecked by the lead).** `RetryBudget.R = 119999/120000`,
so `R^(2^25) = 2^-403.41`, still below `2^-389`; the certificate is in any case
dominated by its other term, `D^26 = 2^-390` with `D = 1/32768`. So the strong bound
`≤ 2^-389` survives at `2^25` unchanged, and `FinalRetry.lower` gives
`≤ 2^-390 + 2^-273 < 2^-272`. Dan's reading of the code is right: `T` is the modelled
signer length, distinct only from `q`. **Ruling revised: use `T = 2^25` consistently**
(about 70 modules, mechanical), provided every `T`-specific inequality checks, in place
of carrying two values with an alignment lemma. The other dependencies
that are not monotone in `T` were audited by script: 66 targets pass, not rerun by the lead (checklist 2.2.4); `perRequest25` is on main at `17b9b0cfa`.

### Hypertree side in closed form: first results (W2, 23 December; in progress)

Bram: "hypertree constructs can be analyzed in a fairly closed form way so we should be
able to get a good analysis of it with more breathing room for the few time signature
than we had before."

- **The floor is exact.** `c = 2/(131·2^121) + 2^-179`; the exact maximum fibre is
  `⌈2^64/131⌉/2^185` (`Menu.m`, `Menu.exact_limits`). Less than `2.3e-10` μG lies between
  `c` and the common leading term. No room there.
- **Room found in the outer interface, about 66.5 μG.** `Prefix.ceiling` at H is
  999,933.50 μG per step and embeds `half131` and the old tier; `FinalOuter.pay_limit`
  carries these as slack through `tierPad`, though its final bridge only needs the
  reduced tier, `2^-160` and the per-action term. Solving `pay_limit` directly raises
  the ceiling by **66.43 μG** (66.20 of it `half131`), plus 0.024 by paying a `2t`
  increment on non-strong keys in place of `3t`, plus 0.016 conditional on the stronger
  joint law from the cap-two stage bounds: **66.47 μG in schedule allowance**. Not yet
  shown to be the same amount of `Fits` headroom; needs `HeaderValid` and the schedule's
  consumers re-routed. Against the 248 μG of room against the `pooledBoth` pool (247.42 proved by `batchedRoom`), that is about a quarter more; against the estimated +60 to +136 (checklist A3, 24 Dec) it is of the same size.
- **Filed and reproduced** (`Uniform2753HypertreeLedger.md` (private repository, branch bramcohen/w2-reduction),
  `uniform2753_hypertree_ledger.py` (private repository, branch bramcohen/w2-reduction), `8cc477764`; exact rational replay rerun by the
  lead in a clean directory with its two helper scripts): floor 977,099.2366 μG with
  padding `2.2e-10`; `half131` 66.2017; legacy to final 66.4275; blend 0.0241; new
  tails 0.0157; total 66.4673. Every other hypertree charge is negligible at H: the
  seven tails sum to about `2.4e-8` μG, the fixed terms and bias to under `1e-18`. So
  the hypertree side is one exact floor plus one recoverable interface slack, and
  nothing else of size.
- Route for the 66.43: stop `HeaderValid.funded2754` at `strongAt` plus the terminal
  fee and compare `q(v + fee)` directly with `(qu/β − 2^-160 − q·perAction)/reducedTier`;
  lift the weak and untouched rows through `pay_limit`. **No price credit until every
  affected window is checked.**
- **Window check and units (W2).** Adding the full 66.43 to `HeaderWindows.cap` fails H
  by 0.0625 μG (H's cap multiplier is 1.011 against an existing margin of 0.6707). The
  largest common cap increment is **66.368**, at which all nine windows pass. In the
  unscaled six-price units the room is quoted in, divide by `151/138`: **about +60.65
  μG**, conversion being confirmed. So the room would go from 248.42 (at deep 1,011.982; 247.42 proved by `batchedRoom` at 1,012.982) to about 309.1
  (399.9 with the narrowed index range), not the 314.8 first noted.
  **Confirmed (W2):** `ChainDetailedLedger.combined` charges `151/138·(lo + hi)`, so a
  cap increment of 66.36 is +60.646887 unscaled; the pool cap becomes 6,298.486615 and
  the balance **309.07 μG** (308.07 on the batched upper targets with the public deep
  figure). The mean stays under 40,000 and `FinalReserve.unscaled` under 22,400. The
  narrowed index range needs its own ratio and cutoff replay before the two are added.
  **Filed and reproduced** (`Uniform2753DirectWindows.md` (private repository, branch bramcohen/w2-reduction),
  `uniform2753_direct_windows.py` (private repository, branch bramcohen/w2-reduction), `4dc375336`; rerun by the lead): all nine windows
  pass at +66.36, margins from 0.0082 μG at H to 43,751 at O; balance 309.069802 (old
  deep) or 308.069615. The note carries the replacement theorem and the consumer path.
  Adopted on paper as the route for this slack; in `ChainDetailedLedger.combined` the
  old gain keeps being subtracted in the room expression (or 19,453.84271 is lifted by
  66.36) so the two do not cancel. Lean for it waits behind the items on the ladder.

### First estimate of the truth for the few-time signature (lead, local study, 22 December)

`lead-build/ringknobs/truth/REPORT.md` (not in any repository; local to the lead's build machine), scripts and raw outputs alongside. One study,
not yet checked by a second party. An estimate, not a security claim.

**At window H, in μG:**

| quantity | estimated truth | range | what the proofs use |
|---|---|---|---|
| `E[Y]`, full coverage event | 13,600 (`E[C] = 2^-116.6`; 13,576 ± 143 at one s.e.) | 12,500 to 15,000 | mean cap 63,222 |
| direct part | 12,600 to 12,900 | 12,100 to 13,400 | stored clipped lane, 12,767 at H; unclipped 26,120 |
| indirect (joined) increment | 400 to 1,100 | | about 9,800 booked beyond the direct lane |
| loads above 28 | 13 | | high cap 3,200 |
| **max-form excess `E[max(c, Y)] − c`** | **about 400** | 150 to 1,500 (first study; later 250 to 550, below and checklist 1.6.1) | 22,539 booked; 22,834 allowed |

**Reading.**
- The direct lane is tight: stored envelope over true direct mean is 0.99 (0.95 to
  1.05). No slack there, and no visible margin either (flagged to W2: as a bound on the
  clipped quantity there is no conflict; as a bound on the unclipped mean there would
  be).
- The gap is elsewhere, and it is large: the non-direct bookings (about 9,800 against
  400 to 1,100 true), and above all **the max form itself**. Only about 3% of the mean
  sits above the floor `c`, while the proof pays close to the whole first moment. The
  true excess over the floor is about 400 μG against 22,539 booked: **a factor of about
  50**.
- Against the radix table: the allowed excess at radix 130 is 15,280 μG. The estimated
  true excess is far below it, and even the true mean is below it. So in truth the
  few-time signature has surplus for at least one more radix step; what is missing is a
  proof that captures it, i.e. a bound on `E[(Y − c)^+]` that does not go through the
  mean.

**Validation.** On eight shortened instances (modulus 33 to 257, 2 to 5 blocks, loads 4
to 24) estimator over brute-force truth was 0.966 to 1.062. The per-history evaluator
matches a literal transcription of the Lean `covered` predicate on a 17-site ring
(12 of 12). Following the joined closure one level deep against full closure on 1,632
full-size histories: ratio 1.0000.

**Limits.** Random-oracle hashes; Poisson loads with the alias weights; all positions
live, weak-key masks ignored; the mapping of block digits to rows and of "direct" to the
ledger's cells taken from the Lean predicates, not traced line by line. The max-form
figure (first study) rests on 1,632 sampled histories with none above `2^-67`, so **the upper tail,
which is exactly what the max form depends on, is thinly resolved** (since resolved for three inequalities, sample reaching `2^-60`, below and checklist 1.6.1). The leader's
few-time signature was not estimated (its definition is available; needs a port and its
own validation). The clipped quantity `min(direct, first)` itself was not estimated.

**What a proof would need to capture it (W2, proof side).** With `Y = pC ≥ 0`,
`μ = E Y`:
- size-biased tail: `E[(Y − c)^+] ≤ μ·Pr*[Y > c]`, where `Pr*` is the size-biased law;
  one weighted tail bound suffices;
- second moment: `E[(Y − c)^+] ≤ E[Y²]/(4c)`, or with both moments the sharp
  `(√(M₂ − 2cμ + c²) + μ − c)/2`;
- better, split `Y = Z + residual` with `Z = min(Y, 2c)` and pay
  `E[residual] + E[Z²]/(4c)`.

Each needs either the full-tape joint coverage of two independent fresh digests against
the same helpers, or a weighted tail certificate, at the actual law for every scheduled
row. Local guard moments and samples do not certify it. This is the second-moment route
(what the leader does for its `Cov2`), now with a measured reason to want it. The local
study has since estimated `M₂` and the size-biased tail (below; checklist 1.6.1, not second-checked), to say which of the three would
capture how much.

**How much each inequality would capture (local study, section 7 of the same report;
two independent estimators, a two-target one validated on seven shortened rings at 0.91
to 1.14, and the size-biased sample; estimates, not claims).** At window H, in μG,
against 22,539 booked:

| route | two-target | size-biased | range |
|---|---|---|---|
| the excess `E[(Y − c)^+]` itself | 289 | 429 | 250 to 550 |
| (3) size-biased tail, `μ·Pr*[Y > c]` | 485 | 722 | 420 to 900 |
| (2) truncated second moment, `E[Y − Z] + E[Z²]/(4c)` | 454 | 791 | 410 to 950 |
| (1) plain second moment, `M₂/(4c)` | 1,273 | 1,490 | 1,100 to 2,200 |

So even the plain second-moment bound would pay about 1,300 where the first-moment route
pays 22,539, and the truncated form or the weighted tail would pay about 450 to 800.
`M₂/μ² ≈ 27`. The second moment is carried by histories that cover one whole path (in
3,256 of 3,350 weighted histories the second target stays on the first target's site
through all 46 rows); 96% of the excess comes from per-history coverage between `2^-74`
and `2^-68`. The tail is resolved for these three inequalities (sample now reaches
`2^-60`); not for third moments or above, and a class of histories the estimator never
visits (several fully covered paths at once) cannot be excluded.

On the direct lane (W2): the stored 12,628.38 is neither a bound on the clipped quantity
nor on the unclipped coverage mean. `Block.direct` is a fee majorant and `first` a mean
majorant; `ChainBinsReplay.cell` takes `min ≤ left` and pays `direct` alone. So it is a
transformed fee majorant, and a study mean slightly above it would not contradict it.

## Status by stage

Every part of the proof moves through four stages, in this order. A later stage is not
started while an earlier one is empty, and this table is updated in the same change that
moves a cell. The R1 to R6 labels in this table are the skeleton's own labels for parts of the reduction and are unrelated to the checklist's risk numbers R1–R8; the checklist divides the reduction into its section 2.2 groups instead.

1. **Approach**: the argument in a sentence, and what it reuses.
2. **Estimate of truth**: a script or measurement giving the number, with its margin.
3. **Math**: a written argument whose every step could be handed to Lean.
4. **Lean**: compiled, with no hypotheses left.

| part | approach | estimate of truth | math | Lean |
|---|---|---|---|---|
| **Overall route** | our chain bounds the leader's max-form quantity with its own heavy/light discount (`MomentPrice.fee`), not by plain first moment; reuse of their bound limited by the range of Q and by what `Screen` asks (item 0) | size model of 9 Dec: 2,753 first moment, 2,745 centred second moment; second-moment estimate of the excess 250 to 550 μG, not second-checked (checklist 1.6.1) | second moment: `m₂ ≤ μ² + w_max·μ` argued on paper; mean: tables only | conditional top `fundedMessages21` on main at the old point (checklist 2.4.1, 2.4.2) |
| **Fallback at 2,753** | frozen few-time signature, four changed upper trees (`archive/Uniform2753Frozen.md`); **count screen adopted 22 Dec (checklist 1.3a): start count at most 2, signer and key selection only, zero wire bits; strict signing budget closes after a child repair; retry bound and signing cycle model still to be repriced with the screen** | integer check passes for the earlier variant; byte count reproduced on the current layout 22 Dec (checklist 1.1, 1.3a) | 31 items listed: 28 cite private Lean, 8 are endpoint groups, five with paper routes and three open (checklist 2.3.2), two endpoints neither closed | private `Uniform2753*.lean`, 36 on main, never built by the lead; only a 2,755 `candidate` exists, in excluded modules, not on main |
| P1 `three` | first moment, grid of rows | booked table equals saved per-cell tables rounded up, 1,870.231; the cell prices come from an unreproduced floating-point computation, not public (24 Dec) | written (on the three-grid branch, merged at 211d92210); `cap` open as mathematics (checklist 2.1.3) | merged on `main` at 211d92210 (`byGrid`, `src/Uniform2754ChainThreeGrid.lean:184`); conditional: `Menus`, the cap and the 25-row bound open; no bridge to the top's `three` on main (checklist 2.1.3) |
| P2 `complete` | first moment, 25 rows | none identified | conditional | conditional on main; row 0 written (not on `main`; checklist 2.1.4) |
| P3 `incomplete` | first moment, cell checks | replay agrees, 508.13 | written | conditional on main: `hasPrices` over the uncommitted catalog plus 2,016 `CellCheck` open (checklist 2.1.5) |
| P4 `late` | first moment, weighted closed form | replay agrees, 1,144.000 | written except O3 (mathematics) | on main `weightedLate` is conditional on O1 to O5 and bounds `Edge.late`, one summand of `other` via `edgeSplit` (given the excluded EdgeTable); no call chain on main carries it into `other`, and its module imports the uncommitted `DpSharedRows`; the closed form on `bramcohen/w6-late-assembly` is unverified, its last isolated build was not sound (checklist 2.1.1) |
| P5 `retained` | first moment, warm and terminal | replay agrees, 951.624 / 117.579; a branch pins 958.920 | warm written only at 958.920; terminal sum open (checklist 2.1.2) | warm on `bramcohen/w7-warm-midpoint`, building; no bridge to the top's `four` on main (direction mismatch, checklist 2.1.2) |
| P6 `deep` | ordered accounts | partial exact assignment on paper, 8 of 11 premises (1,011.37 μG; "`deep`: a partial exact assignment" above); report and tables not yet in a repository (checklist 2.1.6); on fresh moments 77 to 144 over the booking (checklist R5) | conditional; premises must be restated after rebooking | conditional on main at 1,361 or more (`repriced`); accounts on `bramcohen/w5-owner-followups` (checklist 2.1.6) |
| R1 `includes` | queries of the images lie in the declared set | none | lemma 1, written | private closure lemmas only |
| R2 `setup`, `prior` | sampling matches the original | none | `prior` follows from R1 | `factory`, `extPrior` on main (2,755-era `Alias29` declarations); for the current top, `prior` is closed only in `fundedResampled21` (checklist 2.4.2) |
| R3 `other`, `bound` | outside queries paid by a one-time allowance | arithmetic only (`Stopped.budget`) | none | the arithmetic |
| R4 `laws` | tail laws on tree positions; redone for 2,753 | none | seven subset laws on paper, unread; citation check done 23 Dec (checklist 2.3.1) | proved only for the 2,754 trees (checklist 2.3.1) |
| R5 `traces` | replace per-key `Charged` by an averaged fixed-row bound: actual → raw game → chance given the released plant → charge at a row chosen before averaging | none | lemmas 7, 9, 10, 13, 15, 18–26 of the thirty; unreviewed; rests on the plant, descent and compiler, which are paper only | none for the current top; the global comparison is stated nowhere in Lean (checklist 2.4.2); older lemmas on a branch, uncompiled |
| R6 `rest`, `small` | typed per-query charge: every query type pays `(a, b)` with `a + b ≤ c`; second-order terms into `lossCap` | accounting read: no slack outside `c`; the table's rows are exact rationals | written in private `Alias29Game{Bind,Fixed,Transport}.md` (W2's summary); unreviewed | `Alt131.charges`, `Alt131.guard` only |
| I1–I6 images | whole-run theorems per image | keygen: priced count 394,883 < 395,263 (2,755 in-Lean model only, arithmetic; checklist 1.5.2) and the moment inequality `keygen_le` are on main (491,162 is the worst-case cap used for cycles); verify unmeasured | keygen written; sign: on main `Links.attempts` open (ring exit, hypertree-sign run, `pack_sig`; checklist 3.7), one routine (`pack_sig`, `PackOk`) via the private tree; verify: 2 of 30 sections proved, about 377 of 1,843 words | 2,755 image only: keygen whole-run theorem, and sign under `Links` (checklist 3.7); concludes no field |
| A admission | direct | n/a | n/a | reported proved for 2,755 in the excluded module `Alias29Images` (`tables/EXCLUDED.csv:215` records only the exclusion; not built from a fresh clone); not on public main |

Counts: 16 parts; approach stated 15, estimate present 7 (P6 added, checklist 2.1.6), math complete 1
(P3; P4 and P5 open, see their rows; 24 Dec), Lean complete 0 for the 2,753 line (fallback).

## The route Bram proposed, and what was built instead

Bram's route: show our few-time signature is like the leader's but better, and reuse the
leader's argument. What exists:

- **Reused (2,755-era chain; see TOP_OF_CHAIN section 9, no theorem on main links the current top's `InstallGame` to `detGame`):** the leader's game. Our chain instantiates their detached game unchanged
  (`config`, `detGame`, `detBad`), with their per-attempt charge shape max(c, X): `c` the
  fixed cost, `X` the coverage at the target (`price = max Alt131.c …`).
- **Not reused:** their bound on that charge. Their top theorem is the max form
  (`ideal_secure_maxform_r97_avg_2899`), which charges only the excess of `X` over `c`
  and needs a second moment. Ours pays `c` plus a discounted mean of `X` (`MomentPrice.fee`, heavy/light; see the correction below), and the
  six prices P1–P6 are that mean, computed row by row from tables.
- **Missing:** any comparison between our coverage and theirs. No statement on main says
  our `X` is dominated by theirs in any sense. "Better" is established only as a number.

Why the second moment was dropped (9 December): the ring's measured second moment was
2^8.6 times the squared mean at two blocks and 2^14 at three, so a plain second-moment
bound was hopeless. The heavy/light split (heavy configurations by first moment, the rest
by second) was named as worth measuring and was not followed up. The size model then
gave 2,753 by first moment and 2,745 by centred second moment.

What reuse would mean, read from the leader's source on main: their top theorem
(`ideal_secure_maxform_r97_avg`, `EarlyTailBridge2899.lean`) is abstract in the scheme
`P` and the predicate `covered`. It bounds `Pr[detBad]` by
`Q·B + e^-255 + θ·(Q·q + (Q·q)²) + m₂/θ` given two statements about coverage at an iid
tape of digests:

- `MaxFormHyp`: `E[max(c, Ycov)] ≤ B` (`BlindBoundMaxForm.lean:310`);
- `Cov2Hyp`: `E[cov²] ≤ m₂` (`EarlyTailBridge2899.lean:357`).

Outside the vendored modules nothing on main mentions either (0 files; 27 use `detGame`).
If our scheme fits their `P`, security reduces to those two statements about our coverage.
Whether it fits is not established: their closed instance fixes the group `ZMod 2^94`
and a line `r + i`, and our lifetime structure, blocks and linking may not match an iid tape.

Fit, part one (Amine, 23 December, read from sources, nothing compiled; 2,755-era chain, not `fundedMessages21`, see TOP_OF_CHAIN section 9): our
configuration already is an instance of their abstract scheme. `config g` builds
`Prm.mk (fun r i => r + i) (2^26) (uniform Salt) g.acc g.dist g.oth`, with group
`Salt = ZMod (2^92)`, line `r + i` (their required form with step 1), uniform start, and
`covered := event`. So the abstract theorem applies to our `P`; their closed 2,899
instance does not (it fixes `ZMod 2^94`), and the early-hit rate becomes
`(2 − accProb)/2^92`, which `RootEarlyExperiment.lean:19-23` already bounds. Still open:
whether their coverage quantity `Ycov` for our `covered` is the quantity the six prices
average, and what `B` and `m₂` it would need.

Fit, part two (Amine, same day, reading only). Written out for our scheme,
`Ycov = Σ_j odds · wt j · volume (tier j) (gathered xs j)`: acceptance chance times the
chance that a fresh digest lands in what the earlier answers cover, summed over places.
The chain already bounds it by `price = max(c, that sum)`, an equality apart from the
floor `c`. Against the six prices (`occurrenceCost`, the average over buckets of a unit
cap times the average over tickets of a hit indicator):

- matches: the inner average over tickets; the tier, bucket and size indices;
- does not match term for term: (1) the factor `odds · wt j` against `Load.unitCap k`,
  a unit conversion that is the content of the score table, unchecked; (2) `Ycov` is for
  a fixed list of earlier answers and the prices average over uniform buckets, so the
  match needs the adversary's bucket distribution dominated by the uniform one, not
  found stated for `Ycov`; (3) `covered` splits into regular or header, and which price
  pays the header part was not traced.

So the prices are, up to those three points, an average of the leader's `Ycov`. With an
iid tape, as `MaxFormHyp` and `Cov2Hyp` use, point (2) is not needed.

Fit, part three (Amine, same day, reading only): at an iid tape it is the same quantity.
`Stopped.charge` prices the whole tape (`cost (price u tape) q`), allowed because
`covered` is monotone in the list, and `allQueries` (`Alias29ColumnShort.lean:85-92`)
takes the ledger's grid averages and concludes that the key-average of that charge is at
most `q/2^127`. So the six prices bound the tape-average of the `Ycov`-shaped sum, then
the average over keys. They do not bound the posted bill or the stake. Two links not
traced: the unit step between `odds · wt j` and `Load.unitCap k`, and that buckets built
from an iid tape follow the law the uniform bucket average stands for.

Fit, part four (Amine, same day, reading only): the three untraced points settled.

- Units: an inequality at scale 2^127, `2^127 · odds · wt j ≤ Load.unitCap (tier j)`
  (`pay_cap`, `Alias29ExternalLocal.lean:46-53`). The slack is two ratios: `odds` against
  `Alt131.acc` (between half of it and all of it) and the place weight against its rate.
- Header: not in the six averages. It is the constant `reserve := 1/10^6`
  (`Alias29ExternalFees.lean:25`), proved by `headerOK` and carried inside the regular
  price `a` through the ledger field `reg`.
- Buckets: the law is explicit. A batch of accepted draws is a multinomial count vector
  over places, then uniform within the body (`conditioned`, `Alias29Trajectories.lean:13-16`);
  the conversion to the grid average is the `matchesTest` field of `TableLaw`.

Not traced: how `forecast` and `Distinct.total` combine per-place bounds into grid sums.

**What this means for the route (lead's reading, to be confirmed by W2).** Our chain is
already the first-moment proof of the leader's `MaxFormHyp` shape: it bounds
`E[max(c, Ycov)]` by `c + E[Ycov]` and computes `E[Ycov]` from tables (the accounting
above: `c` 0.977 U plus coverage about 0.023 U per query). The two routes share
everything except how `E[max(c, Ycov)]` is bounded. So the comparison question narrows
to two things: (i) can `E[Ycov]` for the ring be bounded by a structural argument (block
by block, or by domination) instead of tables; (ii) is the excess form
`E[(Ycov − c)⁺]`, with a heavy/light split, enough smaller than `E[Ycov]` to be worth it.

W2's first answer on item 0 (23 December, paper only, interim):

- Fit: yes for the abstract detached game on `Salt = ZMod 2^92`, `T = 2^26` (the 2,755-era value on main; `2^25` at 2,753, checklist 2.2.4), early-hit
  rate `r ≤ 2^-91`; `Game.mono` and `Game.other` supply `hmono` and `hoth`. Confirms the
  written-out `Y = p·Σ_j wt_j·V_j` with the header inside `V`.
- **Catch 1, range of Q.** The leader's theorem as actually stated has cap
  `N = 2^34 + 2^22` and needs `Q·r ≤ 2^34`, which with our rate is guaranteed only for
  `Q ≤ 2^125`. At `Q = 2^127` it fails even with `r = 2^-92`. So their two coverage
  hypotheses cannot be used over the whole range as they stand: either rebuild the
  early-hit tail at a larger mean (about 2^36) or give a separate argument for large `Q`.
- **Catch 2, what `Screen` asks.** `Screen` needs `Comparison.cover` and `.fixed` for
  every permitted `L` and row. A bound on `detBad` alone does not give that. The leader's
  theorem could only be used inside a new reduction from the stake to `detBad`, keeping
  the strong / usable / failed key averaging.

**W2's second-moment bound (23 December, paper; lead checked the outline, not the
source lemmas).** For a fixed good key and an iid tape, write the coverage density as
`C = Σ_j w_j·V_j`, with `V_j ∈ [0,1]` the bucket share at place `j`, header included.

1. Given the count vector, bodies at distinct places are independent.
2. `v_j(n) = E[V_j | n_j = n]` is increasing in `n` (append coupling, `Event.monotone`),
   and `v_j(0) = 0`.
3. Counts are multinomial, so for `i ≠ j`, conditioning on `n_i = h` makes `n_j`
   binomial with fewer trials: `E[v_j | h]` decreases in `h`. Opposite monotonicity gives
   `E[V_i·V_j] ≤ E[V_i]·E[V_j]`.
4. With `V_j² ≤ V_j`: **`m₂ = E[C²] ≤ μ² + w_max·μ`**, where `μ = E[C]`.

Constants: `w_max ≤ 828/(29·Zm) ≈ 1.01e-11` (`Alias29Distinct`); acceptance
`p ≥ Alt131.acc/2 ≈ 4.6e-6`. For shorter tapes, `μ(t) ≤ μ(T)·min(1, t·(w_max + 1/T))`.

**Caution (W2, 23 December, correcting any reading of this as "second moment close to
the squared mean").** At these scales `w_max·μ` is not small beside `μ²`: for
`μ = 2^-127/(4.6e-6)`, `w_max/μ` is about `8e21`, so the bound is dominated by the
`w_max·μ` term. Also, in the leader's proof (`Match/J9Bill:509-538` at `7f158394`)
`Ycov = accProb × cov`; `MaxFormHyp` and `RhoHyp` use `Ycov`, while `Routes.Second` and
`Cov2Hyp` use raw `cov²`, so the raw second moment is multiplied by `accProb²` only for
`RhoHyp`; and their final theorem (`ideal_secure_j9_of_signed`) requires signed maxima,
not the second-moment route. Any comparison through "one bound" has to pick which of
these it means.
All per key; if only the key-average of `μ` is controlled, a uniform cap on `μ` or
key-wise versions are needed.

Consequences. ~~The second moment is essentially the squared mean~~ (withdrawn, see the
caution above: the `w_max·μ` term dominates). What stands: the bound has a closed form
and needs no pair tables for the early-hit term. The 9 December measurements (2^8.6 and 2^14 times the
squared mean) were of local shares over four signatures, not of this globally weighted
iid quantity, and do not contradict it (W2, citing private `golf/ROADMAP.md:293` and
`golf/LEADER_REPLAY.md:10-20`). This is the outline of the "like the leader but better"
statement for `Cov2Hyp`: the same negative-association argument, with our weights.

**Catch 1 is already handled on main for the 2,755-era Alias29 chain (for the current top see TOP_OF_CHAIN sections 3 and 8: `Q ∈ {1, 2}` needs a keygen call floor) (W2, read from `dd389224` (not found, to be traced)).** For `Q` between 2^125
and 2^127 our chain has its own early-hit tail: `allQueries → tightCovered` picks
`L = 2^40` and a window; the range crosses four windows with caps of 2.3e10 to 7.2e10;
`RootEarlyFM.FactorialCount.gen` gives `E[(1+v)^K] ≤ (1 + 2^-91·v)^Q`, and the tail bound
pays `2^-367` plus twice the cap times the raw key mean. That is a first-moment union and
needs no second moment at large `Q`. For small `Q` (≤ 380,688) main uses `markShort`
with `L = Q`. Also, a literal replacement by the leader's `Q·B` would lose saturation:
our `cost(x, Q) = floorQ·Q + 1 − (1 − (x − floorQ))^Q` is tighter than `Q·x`.

**Correction to the lead's reading above (W2, 23 December).** Our chain is not a pure
first-moment bound. It already uses a truncated second-moment, heavy/light discount:
`MomentPrice.fee(b, x) = x − cut + cut²/(4b)` with `b = 0.78`
(`Alias29Conditional.Block.best`, `Alias29Local.Prefix.second`,
`Alias29Totals.{directFee, linearFee}`). The 22,400 pool pays repair plus
min(direct, first) plus high and header; 40,000 is a separate linear ordinary bound,
before high and row inflation; `Alias29ExternalFinish.finish` uses both, with
saturation. Consequences:

- The "coverage about 0.023 U" in the accounting table is not a certified bound on the
  raw mean `E[Y]`. A plain `E[max(c, Y)] ≤ c + E[Y]` with the linear budget alone would
  overshoot the whole allowance, by up to about 17,099 μG at 0.040 before high.
- So the 9 December idea (heavy/light split) did not fall away in the Lean chain; it
  fell out of the documentation and the lead's account.
- A replacement for the tables must certify either the discounted forecast or a
  genuinely tighter raw mean.
- If the leader's theorem were used, a finite second moment is not enough: optimising
  `θ` needs `m₂ ≤ R²/(4A)`, `A = Qr + (Qr)²`, `R` the room left after `Q·B`. At
  illustrative `B/U = c/U + 0.0224` the largest allowed `log₂ m₂` is −186.9 at `Q = 1`,
  −146.9 at `Q = 2^40`, −95.9 at `Q = 2^125`.

**Where item 0 stands.** The early-hit side is already ours and already better than the
leader's (wider range, saturation kept), so the leader's theorem is not to be swapped
in. The second-moment bound above is available if an excess form is ever wanted. What
is left of "why are the proofs huge" is the discounted coverage forecast (see the
correction above), computed from tables. Asked of W2: a closed form per tier for expected share as a function of count.


### Can the tables be replaced by a closed form? (W2, 23 December, paper and existing measurements)

**C1. An exact closed form exists and is useless.** For one tier, with the target `x`
fixed, each helper contributes a bitset `B_x(h)` of visited and sent sites and test
outcomes; the event is a function `F_x` of the OR of the bitsets. So
`v(n) = E_x[ e_∅ · M_x^n · F_x ]` with `M_x[A,B] = Pr_h(A ∪ B_x(h) = B)`, and for a place
of weight `w` the binomial mixture is `E_x[ e_∅ · ((1−w)I + w·M_x)^t · F_x ]`. It is
exact, and has thousands of sites per layer. Conditioning on the same `x` before taking
powers is essential.

**C2. Simple laws fail by orders of magnitude.**
- One rate, `1 − (1−s)^n`: every desired sibling is reachable with mass ≥ 1/4096, so
  `v > 0.98` by `n = 2^24`; any concave majorant through 0 is then ≥ 0.98·n/2^24, absurd
  against `μ ~ 2^-116` at load 1.
- Concave domination even truncated at load 28: the minimum slope is attained at 28 in
  every tier, so a concave majorant of the current per-load prices costs 11,289,982 μG
  against a linear total of 28,403, and 8,840,429 against the discounted 13,267. (Costs
  of dominating recorded certificates, not lower bounds on the exact `v`.)
- Merely dropping the heavy/light discount costs 15,136.6 μG unscaled, against a reserve
  of 247.4 (6,237.84 pool of `pooledBoth`; `fundedMessages21` as stated on main can be instantiated only at the older figures, TOP_OF_CHAIN section 4, and the warm re-pin would cost 7.296, checklist 2.1.2). The reserve allows about 1.9% of the direct baseline.

**C3. The block transition matrix, tested in part** (private
`trade2755/Uniform2754MatrixStudy.md`, `Uniform2754WithinBlock.md` (private repository)).
- State that works on the tested words: `k` centres, `a` just released (barred), `b`
  released two words ago (late only), deferred-send flags; older helpers contracted into
  coefficients of `(1+rz)^(n−c)(1+2z)^(c−h)(1+4z)^h`; update `(k,a,b) → (j, k+m+t−j, a)`.
- Initial follow-along count alone is not Markov: a helper released one block ago cannot
  re-enter, an older one can. The state must also carry pending repair constraints.
- Measured on the first seven direct words, 78 costs: keeping ages and a discount for one
  eligible arrival is **cheaper** than the detailed fallback by 1.3% to 1.9%. Coarser
  summaries cost +7.3% to +13.7% (late arrivals anywhere) or +7.6% to +16.1% (all
  activations alike). A 7.25% penalty exhausts the reserve at 3,411 μG of spend.
- Not a ledger estimate: the benchmark excludes masked repairs, ordered branches, guard
  and continuation reweighting.

**Verdict.** No validated short structural replacement yet. Keep the screened guard
discount and the current tail and saturation. The one test worth running before any
rewrite: the `(k, a, b)` coefficient basis on the full continuation-weighted prices,
keeping disjoint first-miss obligations. This is about proof size, not about whether the
proof goes through, so it sits behind the reduction items.

**Derisking item 0 (Bram, 23 December: comparison first).** Assigned to W2, paper only:
does our scheme fit their `P`; what `B` and `m₂` are needed and are they plausible given
the measured moments; is there a domination statement, per block or after a heavy/light
split, that replaces the tables behind P1–P6; where does it fail.

Second reading of R5 by Amine (nothing compiled): agrees per-key domination should not
be expected. With `gap` free, statement (a) is vacuous and its content moves to
`E[(stake − chance)⁺] ≤ lossCap`, which average domination does not give. `adv`, `u`,
`f`, `gap`, `exceptional` are supplied by nobody, so the pair is not yet defined for the
actual player.

The question as first recorded: is there a comparison statement
(our coverage law dominated by a law the leader's argument already handles, per block or
after the heavy/light split) that would replace the tables behind P1–P6?

## Derisking order

Work the math in this order. An item is done when it has a written argument whose every
step is a statement that could be handed to Lean, or a script whose output shows the
inequality with its margin. Lean comes after. Bulk Lean on low-risk leaves does not move
this list.

| # | risk | why it ranks here | what would kill it | derisking action | state |
|---|---|---|---|---|---|
| 1 | R5: `traces` is per key, the written work bounds an average | no argument exists; the security field rests on it | neither a per-key statement nor an averaged `Screen` can be proved | write the argument for (a) or (b) on paper | W2: per-key route false; full paper argument given with a changed `traces` (averaged fixed-row bound); unreviewed |
| 2 | R6: the secret-address event (player path) | if it is not paid by the per-query charge `c`, it costs about half the whole allowance, against a 22,400 μG pool | the event is not inside the charged "other" event | show the event is charged by the 1/2^128 term already inside `c` (`Alt131.guard`), or restate the game so it is | paper route found (W2, private `Alias29Game*.md`): the event is the `(f, 0)` row of a typed table, every row within `c`; unreviewed, not in Lean |
| 3 | P6 `deep` | the lowest literal supplier on main is `repriced` at 1,361 (every one is conditional, none reaches 1,012.982; checklist 2.1.6); needed 1,012.982; the difference, 348.018, is above the 247.423 reserve, which is against the 6,237.84 pool of `pooledBoth` only (24 Dec) | the eleven named premises of `deep_of_accounts` (`src/Uniform2754OrderedDeepAccounts.lean:60` on `bramcohen/w5-owner-followups`) do not all hold numerically | evaluate each of the eleven numerically from the workbook | audited: two premises fail as booked, three have no bound; a partial exact assignment (8 of 11 premises) now exists on paper, 1,011.37 μG (checklist 2.1.6) |
| 4 | the 2,753 scheme itself (fallback line) | everything about the candidate is redone for it | the parameters do not fit, or the upper-tree chain's hypotheses fail | parameter check runs and passes (below); read the `Uniform2753*` chain and add its open hypotheses as leaves | check run; upper chain read on paper as 31 items ("thirty-one numbered items" below) |
| 5 | I2: keygen compression budget | **downgraded 23 Dec.** Not a failed budget: `Alias29Cycles.fixed` states, as arithmetic only with no machine premise (checklist 3.3), deterministic core + priced top search (12,511) = 394,883 < 395,263, and `Alias29Powers.keygen_le` proves the moment inequality `rate 395263 ^ (tree 3 + 12511 + 3) < 2^16`. 491,162 is the worst-case cap, used for the cycle bound | the statement tying the image's compressions to that moment is absent; for 2,753 the changed top, packets and execution must be repriced | write the expectation statement; reprice for 2,753 | numeric side done for 2,755 (arithmetic only) |
| 6 | I3, I5: verify cost | verify is the least covered image; allowed 2,258 calls and 550,600 cycles at 2,753 (2,257 and 550,400 at 2,752; checklist 3.5, 3.6) | the real image exceeds either | measure the verify image on the emulator, worst case | not started |
| 7 | R1, R4: `includes`, `laws` | `includes`: no evidence; `laws`: seven subset laws on paper, unread (checklist 2.3.1, R4); `laws` moves with the upper trees, so it is redone for 2,753 | a query the images make is outside `D`; a tail law fails | state each; check `laws` numerically | `laws` on paper, unread; `includes` not started |
| 8 | P2 `complete` | no numeric evidence identified | a row exceeds its cap | find or write the replay for the 25 rows | not started |
| 9 | P1, P3, P4, P5 | replays exist and agree with the targets | | none needed before Lean for the replays; P4 (O3) and P1 (cap) need mathematics (checklist 2.4.2) | low risk except P5 (checklist R7) |

Item 2, accounting (read 23 December from `origin/main` `dd38922` (not found, to be traced), statements only, nothing
compiled). With U = 2^-127 and q ≥ 100, the per-query allowance is spent as:

| piece | value | scope |
|---|---|---|
| `c` (`Alt131.c`), the rate of every step | 0.977099 U | per query, charged in full |
| coverage | about 0.0228 U | per query |
| `half131` | 6.62e-5 U | per query |
| `lossCap` | 2.23e-7 U | per query |
| unbilled | about 2.8e-9 U | per query |
| fixed terms | 0.9125 U | once |
| `extras` | ≤ 1.3955 U of a 2 U reserve | once |

Consequences:

- The sum is an equality for q ≥ 100 (`loadCeiling`). There is no per-query slack: a
  separate additive q/2^128 = 0.5 qU does not fit anywhere.
- The 1/2^128 inside `c` is not unspent. `c` is charged whole, as the floor of the
  per-step rate (`price = max c …`), whatever the actual `oth` is.
- A real hash query outside the message frame becomes exactly one `other` step
  (`Alias29ColumnOpponent.lean:35-42`). A secret-address query is such a query.

So the secret-address event is affordable in exactly one way: it is one of the things
`oth` fires on, and the real `oth` still has mean ≤ `c`. `Alt131.guard` reads as that
design: `c ≥ 1/(135·2^121) + 1/2^128 + 1/2^184`, with 0.006/2^128 left over. What is
missing is the real `oth`: no `Key`, `Screen` or `Reduction` is constructed, so Lean does
not say what `oth` is. The derisking statement is now precise: **write down the real
per-query bad event as a union of named events, and show its probability is at most
0.948/2^128 + 1/2^128 + 1/2^184.** `c` depends on the upper trees, so this is redone for 2,753.

Item 3, `deep`, numeric audit by W5 (23 December; `W5DeepEvidence.md` and `.py` on private
`bramcohen/w5-census` (private repository) `ad6582e23`; not rerun by the lead). `deep_of_accounts` has eleven
named premises. In ticks (2^20 ticks = 1 μG):

| premise | result | margin |
|---|---|---|
| `ht` terminal | supported | +1.19e-8 final |
| `cap` (S+F+C ≤ 557,441,825) | supported with the archived allocations | +15,206,200 |
| `hr` | supported as an archive diagnostic; one physical schedule unverified | 0 against the delta cap |
| fine / coarse | supported, conditional on archived end prices | +9.05, +17.22 |
| `start` | partial: 0 by construction; no full physical class cover | |
| `hp` | **does not hold with the booked budgets**: needs 193,141,888 more ticks (184.2 μG) | |
| `gap` | **literal form fails**: −4,802 at the worst load, 18 failing loads, 576 failing dates; an adjusted invoice fits | +0.537 adjusted |
| `shortFine`, `other`, `short` | no standalone bound | none |

The premises interact. Rebooking `hp` exactly, holding the rest fixed, takes `cap` to
−177,935,688. A scout rebooking of everything leaves `cap` at +1,069,161 (about 1.02 μG)
as a floating-point forecast. **No single assignment satisfying all premises exists yet.** (Superseded in part: an exact assignment for 8 of the 11 premises exists on paper, 1,011.37 μG, with a regenerated endpoint table; `deep` section above, checklist 2.1.6.)
So `deep` at 1,012.982 is not shown false, and is not supported: the estimate-of-truth
stage is open, with a forecast margin near 1 μG.

**Item 2, the paper route exists (W2, 23 December; found in private
`trade2755/Alias29Game{Bind,Fixed,Transport}.md`; not on public main; unreviewed).**
Verdict: ordinary typed slots fit `c`. There is no additive `q/2^128`.

With `f = 2^-128`, `C = 1/(131·2^121) + 2^-185`, `W = 1/(135·2^121) + 2^-185`, `M = 2C`,
`P = 131·2^121 − 33`: at a fresh off-path query, charge the union of (a) matching one
still-hidden input and (b) matching one protected reduced output. Query types are
mutually exclusive and give the pairs `(a, b)`:

| query type | a | b |
|---|---|---|
| secret salt address, or seed / coefficient address | f | 0 |
| ring guard, seed → wide | f | W |
| ordinary unary / pair / fold | C | C |
| wide → ordinary | W | C |
| field start → ordinary | 1/P | C |
| Merkle / matching node | 0 | M |
| selected WOTS word with correct carry | 0 | 128070/2^144 |
| replays and recognised genuine reads | 0 | 0 |

Every row has `a ≤ f` and `a + b ≤ c`, by `Alt131.charges` and `Alt131.guard` (which is
for seed → wide, not the salt query). So the secret-address event is the `(f, 0)` row,
inside `c`.

What the statement is, and is not. It is not "the real `oth` is at most `c` conditionally
on each history", and not every raw final step fits `c`:
- Pay `E[Σ a]` before fixing the plant; then fix the plant and average fresh reply coins
  inside the induction, with potential `n·f + 1 − S(n) + S(n)·1[seen or hit]`,
  `S(n) = (1 − (x − f))^n`, `x = max(c, coverage)`. An ordinary step fits by
  `a + S(n−1)·b ≤ f + S(n−1)(x − f)`.
- Double-leaf and triple-root finals alone exceed `c`. They are paid by reserving the
  fresh predecessors and spending 2 or 3 slots on the completed final.
- Out-of-order completions, raw splices and two hidden leaf endpoints are second order:
  with the retry cutoff, `q·(17f² + 4·2^-272)`, which fits `lossCap`.

It relies on typed disjointness, single-target uniqueness and the plant-release
invariants of `GameBind`, and needs a fixed row before averaging public tapes.

**Item 2 at 2,753 (W2, same day, paper).** For the frozen preferred profile the
per-query charge `c` can stay unchanged at the level of local arithmetic:
`Uniform2753Gate` uses the same `KH` and low 144 bits; the single-call leaves of HT0 and
HT3 use `131·2^120`, giving the `(0, M)` row plus a separate second-order exception for
two hidden endpoints; HT1 and HT2 keep the paired 119-bit low leaves. The new matching
moduli affect search, exceptional events and tails, not the per-query `c`. To be
established afresh for the new trees: at least two independent hidden inputs for each
single leaf until jointly disclosed; typed site uniqueness with the new widths, cuts and
nonces; reduced-target uniqueness under the new examined lists; the actual root map and
stages, coefficient group sizes and masking laws; and `a ≤ f`, `a + b ≤ c` row by row.
A change of radix, multiplicity, output bits or release count can move `c`.

**Item 2, what is and is not proved (W2, same day).** No end-to-end proof of the
`GameBind` invariants exists on public main, on Amine's branch or in the private notes.
Components exist (`Alias29ColumnSaltRefresh.fill_law`, `HiddenPool.rerollEV`,
`HiddenPolicy`, `ColumnTop.stable_choice`, `Realize.opening` conditional on `Realizes`,
the waiver in `ExternalEvent`); `Alias29RingDescent` is a machine transition, not a
verifier implication. The transport document itself leaves four things to prove: plant
placement and release, first discrepancy, accepting verifier descent, and the signer's
release dependence. Treat the combination as paper only. For 2,753: the plant argument
relies on chain step ≤ 52, so the width-54 step fields and the cut must be rechecked,
not copied.

**Open design question for 2,753 (W2, 23 December; the two source facts verified by the
lead).** The per-query argument uses a release bound of at most `2g` evaluations per
coefficient packet. On main that is supported by the signer's word rule:
`skipOK_iff` (`Alias29ColumnFamilyBounds.lean:13`) includes `v.count (htW l − 1) ≤ 2`,
at most two largest digits per word. In the 2,753 fold (private
`Uniform2753Fold.lean:47-50`) a word is admissible when `Valid ∧ Covers`: widths and sum,
and the pair schedule. At the time of the 23 December review there was no start-count condition
in the fold or in any `Uniform2753*` file on main. So the `2g` argument cannot be imported for 2,753 unless a
separate bound on the number of field starts follows from `Valid ∧ Covers`, or the
2,753 design adds the condition or changes how field starts are generated. Answered: the count screen adopted (start count at most 2; checklist 1.3a).

*Checked 23 December, two independent ways that agree.* The 2,753 conditions do not
imply the limit. The maximum number of digits equal to the largest value in an admissible
word is **8, 9, 8, 9** for HT0–HT3, against 2 in the current scheme:

- lead: dynamic programme over the transcribed `Valid ∧ Covers`
  (`lead-build/startcount/startcount.py` (not in any repository; local to the lead's build machine)); the bound from the sum alone,
  `floor(sum/top)`, is the same 8, 9, 8, 9, so `Covers` removes nothing;
- W2: on paper, with a sharp witness. Put the maximum on that many uncut digits
  including the last tiered one, and the residual on one other; the last tiered digit
  alone satisfies `Covers` because its schedule visits every pair.

The 2,753 rule is the leader's three-tier folding (adapted from their `S54F/Fold`), which
replaced our `startsOf ≤ START_MAX ∧ FoldOK` (`Alias29JointWord.lean:77`,
`START_MAX = 2`). Assuming starts still correspond to maximal digits, the interpolation
argument would need `k·g + 1` coefficients for a worst-case per-leaf bound with `k` up to
8 or 9, or a separate argument restricting the actual releases, or the limit added to the
2,753 word rule (which costs usable words, so the integer margin of 0.0065 bits must be
rechecked). A proof prerequisite, not an assessment of the scheme.

*Cost of adding the limit (W2, 23 December, exact coefficient extraction, no build;
the unrestricted counts reproduce the published word counts).* Requiring at most 2
largest digits removes 0.0335%, 0.2073%, 0.0318%, 0.2156% of the good words in
HT0–HT3: 0.000483 + 0.002994 + 0.000459 + 0.003113 = **0.007049 bits**, against
**0.006523 bits** spare in the integer product. Charged directly it is over by
0.000526 bits. But a skip-only filter leaves the packing and the examined counts
unchanged and lowers only the usable rate, so the cost would land in shortage and retry
pricing, not in the integer product. The bits comparison alone does not rule it out.

*The options, sized (W2, same day, exact extraction; packet figures from
`Field2755.Grouped.room`, no build).*

| limit on largest digits | bits of good words lost (HT0–HT3 total) | against 0.006523 spare | coefficients needed for g = 12 | answers per packet, g = 4 / 8 / 12 |
|---|---|---|---|---|
| 2 (current scheme) | 0.007049 | over by 0.000526 if charged directly | 25 | 5 / 9 / 13 (as now) |
| 3 | 0.000215 | fits, 0.0063 left | 37 | 7 / 13 / 20 |
| 4 | 0.0000035 | fits | 49 | 9 / 18 / 26 |
| none (8 or 9) | 0 | fits | 97 or 109 | not computed |

The existing `g + 1` answers cannot hold even one extra coefficient: the packet room has
under 128 bits spare and `P > 2^128`. So a limit above 2 costs extra hash calls per
packet, and a limit of 2 costs usable words. The leader's scheme does it differently:
one polynomial per entire tree, with 291 / 627 / 280 / 329 coefficients from
147 / 315 / 141 / 166 calls (`Match/NumParam.lean:28-30` at their `7f158394`).

*How the leader bounds releases (W2, same day, located in their public source; read, not
built).* Not by a per-leaf cap. `Match/CosetNTT.lean:502-588`: a tilted (exponential
moment) bound on the number of exposures across the whole sheet exceeding the degree,
with a union over the tree of at most `2^-168` per layer; `:770-818`: failures padded by
independent words, with the selected tail by equal fibre counts.
`Match/RedPkELaw.lean:327-404` (`signed_layer_overflow`, `planted_overflow`): under
their read and logging conditions, the existence of any consistent signed list over the
cap has probability at most `4·2^-168 = 2^-166`, charged once globally. Their fold
reveals `start = top − digit` (`S54F/Fold.lean:91-92`). So the leader's route for this
lemma is: one polynomial per tree, a probabilistic tree-wide overflow bound, and a
one-time charge that would fit our `residualBudget` if re-established. The method
carries; the counts, field, tilt, physical logging and costs must be reproved for us.
**This is a fourth option beside the table above, and the one closest to the leader.**

*Numeric check of the leader-style tail for the frozen 2,753 trees (W2, same day; exact
integer inequality from the extracted word counts; no build). Reproduced by the lead from
`uniform2753_release_tail.py` at private `bramcohen/w2-reduction` `7ad97ad5f` (stdlib and
`uniform2753_tiers.py` (private repository) only): the four tails and the limit table come out as reported.* With `b_j` the number of
good words having `j` largest digits, the inequality
`2^(H+168)·(Σ b_j z^j / NS)^N ≤ z^D` holds for HT0–HT3 with union bits
`H = 28 / 18 / 9 / 0`, leaves `N = 512 / 992 / 512 / 412`, tilt `z = 3.43 / 2.15 / 3.30 /
2.84` and `D = 281 / 615 / 268 / 328` coefficients. That gives at least 168.76 / 168.13 /
169.10 / 169.46 bits per layer after the tree union, so at most `2^-166` overall. The
leader's own counts also pass.

| | PRF calls per tree, HT0 / HT1 / HT2 / HT3 |
|---|---|
| one polynomial per tree, with our field `P = 131·2^121 − 33` | 142 / 309 / 135 / 165 |
| our grouped packets now | 555 / 1,075 / 555 / 447 |

So this option needs no limit on words and about a quarter of the hash calls for
coefficients; HT3 alone would save 282 keygen compressions. Assumptions: uniform
independent padded good words, with the leader's selected-tail and read/logging transfer,
and one distinct PRF input per call. **Hash counts only.** Not priced: polynomial
evaluation cycles (our `P − 1` has only one factor of 2, so the leader's radix-2 NTT does
not transfer directly), memory, wider address indices, and installing the new packets.

*Evaluation cost, rough (W2, same day, paper; assumptions stated).* Evaluate at integer
points `1..N·L` so the multiplier is below 2^32: `Alias29TreeMul:216-220` proves 74 cycles
for `(acc·x + c) mod P` with `x < 2^32` (not a general field multiplication), and
`TreePoly.pa_loop` gives 80 cycles per Horner coefficient; assume about 100 with overhead.
The current loop is proved for length ≤ 25 and an 808-byte frame, so both would be
enlarged and reproved.

| | cycles for evaluation | against |
|---|---|---|
| keygen (HT3: 412·22 evaluations × 328) | 238 million | limit 2^36 = 68.7 billion; existing keygen estimate 168 million. Fits easily |
| sign, lower three trees | 242 M / 1,074 M / 231 M per attempt | |
| sign, all 26 attempts plus top | about 40.5 billion | the existing sign bound is already 67.86 of 68.72 billion (the in-Lean 2,755 arithmetic model at `2^26`, `Alias29Cycles`; not the 2,753 line's `2^25` figure, checklist 1.5.1) |

So on these numbers the leader-style polynomial fits keygen cycles but **does not fit
sign as it stands**: 40.5 billion on top of a 67.86 billion bound exceeds the limit, and
the sign bound would have to be repriced from scratch, net of the grouped-packet work it
replaces. A cheap halving exists (points `±i`, even and odd halves evaluated once at
`i²`), needing a new indexing proof; no general NTT. Separately, the 282 saved PRF calls
are small beside the keygen count. (Correction, W2, read on main, itself corrected: the keygen
compression gap is open (checklist 3.3). 394,883 < 395,263 is proved as arithmetic only (`Cycles.fixed`, no machine-execution premise) with the top search priced at 12,511, and a
moment inequality over an abstract search cost exists; no theorem bounds the image's keygen compressions by `BUDGET_KEYGEN`, and 491,162 is the worst-case cap used for cycles.)

*Like for like, and the result (W2, same day, paper and exact arithmetic; no build).*
Both schemes need the same starts on a full path (HT0–HT2: 10,752 / 21,824 / 10,752, and
HT3 9,064 once), because the search builds every leaf. What differs is the cost per start:

| evaluation cycles per full attempt | HT0 | HT1 | HT2 | top |
|---|---|---|---|---|
| grouped packets (now) | 21.6 M | 44.0 M | 21.6 M | 18.2 M |
| one polynomial per tree | 241.9 M | 1,074.2 M | 230.7 M | 238.0 M |

So the whole-tree polynomial costs 11 to 24 times more evaluation, replacing (not adding
to) the grouped cost; 26 full attempts is a pessimistic count.

Limit 3: +240 keygen compressions, +240 signing once and +1,174 per full attempt (at most
+30,764), with the frame growing from 25 to 37 coefficients.

**Skip-only limit 2 fits.** Keeping the packing, examined counts and offers fixed and
only skipping words with more than two largest digits, the stage inequality of
`Bridge.stage` evaluates to 0.658 / 0.824 / 0.861 / 0.673 of its bound for HT0–HT3, all
below 1. So the earlier 0.000526-bit overshoot was an artefact of charging the loss to
the integer product; charged where it belongs it fits. Needed: the usable-rate
numerators recomputed (`newSR`) and signing prices repriced. No packing change, no new
evaluation machinery, and reduction lemma 11 holds as in the current scheme.
**This is the lead's working choice unless Bram prefers otherwise** (since adopted in the 23 December ruling, section "Hypertree choices with the ring fixed"). Reproduced by the lead from
`uniform2753_release_tail.py` (private repository, branch bramcohen/w2-reduction) at `e4a71e02b` (exact rationals): stage ratios 0.6578 /
0.8241 / 0.8613 / 0.6735 and the four `newSR` numerators as reported. The modified rule
is items 32–33 of the upper chain.

**Lean check of the 2,753 count screen (25 December, checklist 1.3a).** The five
modules under `Uniform2753.CountScreen` build with `lake build +Uniform2753ScreenDraw`.
[The predicate](../src/Uniform2753CountScreen.lean) uses the parameters in
[the frozen design](archive/Uniform2753Frozen.md) and the [three-tier schedule](https://github.com/Layr-Labs/shrincs.golf/blob/7f158394/submission/ShrincsGolfCandidate/S54F/Fold.lean#L32-L90).
HT3 starts its first chain at zero when the digit is 41. Its other digits need 42.
The new filter applies at selection time and leaves the rank space unchanged.

[The counting proof](../src/Uniform2753DigitCount.lean) uses inclusion-exclusion on
the required pairs. It encodes a word as a power of 2¹²⁸ with exponent equal to its
digit sum plus 1,200 times its start count. [The census](../src/Uniform2753ScreenCensus.lean)
checks that the sums are below 1,200 and that every coefficient fits in 128 bits.
The counts of all words and covering words match `newNX` and `newNS` in
`Uniform2753Bridge`. The table gives the number left after the additional screen.

| Layer | Screened words | Offer multiplier numerator over 10¹⁰ | Stage bound |
|---|---:|---:|---:|
| HT0 | 3276526144358588275813014649465837 | 11867760575 | 0.6578 × 2⁻¹⁹ |
| HT1 | 3127270784207558939199338161207618 | 11974504509 | 0.8241 × 2⁻²³ |
| HT2 | 3124360516055023266339040816760370 | 11976707271 | 0.8614 × 2⁻²⁸ |
| HT3 | 3141662660077027915844630148661146 | 11963683173 | 0.6735 × 2⁻³⁴ |

[The stage proof](../src/Uniform2753ScreenRates.lean) rounds up after each squaring.
The table gives upper bounds, so HT2 rounds up to 0.8614. [The draw proof](../src/Uniform2753ScreenDraw.lean)
counts 144-bit inputs for each carry under the `Uniform2753Bridge` thresholds.
It uses a bijective unranking, independent uniform draws and the original shortage
allowance. The actual search, retry loop and full signing cost still need proofs.

Also from W2: `Alt131.w` is already 54/43, so the maximum width does not grow at 2,753;
what needs rechecking is step indexing and the new cut and tier schedule. A
simplification is available for the masks: keep raw coefficient packets, so the next
atom has chance at most `(1+δ)/((1−δ)P)`, `δ = 2^-127`, still within the table.

Item 4, parameter check (run 23 December, `uniform2753_check.py uniform2753_input.json`):
the integer product has positive spare bits for the listed moduli (for example 0.0072 at
120/68/90/72) and goes negative one step lower (−0.0048 at 119), as `archive/Leader2754.md`
records. This is exact integer arithmetic, so a small positive margin is sufficient. It is
the earlier changed-block variant; the frozen-FTS pilot's own scripts
(`uniform2753_mixed.py` (private repository), `uniform2753_price.py` (private repository)) have not been rerun.

## Two things the skeleton does not yet say

1. **It is about the wrong candidate.** The target is now 2,752 bytes (since 23 December); this document describes the 2,753 line, now the fallback. The only `Submission` in
   Lean is `Alias29.Images.candidate` with `signature := 2755`, in the excluded module `Alias29Images`, not on main. The 2,753 design
   (`archive/Uniform2753Frozen.md`) keeps the few-time signature and changes the four upper trees.
   No images, parameters or admission proof exist for it in Lean.
2. **The upper trees are not a separate branch of the proof.** Whatever the hypertree needs
   is inside the reduction (leaf R below), which is unbuilt.

So the skeleton below is the right shape with the wrong constant. Re-pointing it means a
2,753 `candidate` and re-proving every leaf that mentions it: A, I1 to I6, and R. The six
price leaves P1 to P6 are about the few-time signature, which the 2,753 design keeps; their booked figures move with the scan point (checklist, "What a second scan point touches", 24 Dec).

## Level 1: the hypotheses of `certificate_of_leaves`

| leaf | statement | kind | depends on the candidate |
|---|---|---|---|
| A | `candidate.Admission` | reported proved (not a hypothesis), 2,755 only, in the excluded module `Alias29Images` (`tables/EXCLUDED.csv:215` records only the exclusion; not built from a fresh clone); not on public main; nothing for 2,753 or 2,752 | yes |
| I1 | `candidate.Completeness` | images | yes |
| I2 | `candidate.CompressionBudgets` | images | yes |
| I3 | `candidate.VerificationCycles C` | images | yes |
| I4 | `C ≤ signature * 200` | arithmetic | yes |
| I5 | `candidate.VerificationCompressionLimit` | images | yes |
| I6 | `candidate.Termination` | images | yes |
| P1 to P5 | `Inputs batchedTargets` | few-time signature prices | no (booked figures move with the scan point) |
| P6 | `largeBill (during deepRate) ≤ batchedDeep / 10^6` | few-time signature prices | no (booked figures move with the scan point) |
| R | a `Screen (machinePrograms candidate) player Q` for all players, `3 ≤ Q ≤ 2^127` (the 2,755-era form, as in `src/Uniform2754Skeleton.lean`; the current top is `fundedMessages21`, checklist 2.4.2) | reduction, upper trees included | yes |

## Level 2: what each leaf breaks into

"Numeric evidence" means a script that evaluates the leaf's two sides and shows the
inequality with its margin. Where the column says "not identified" I have not found one;
that is a gap in this table, not a claim that none exists.

### Prices (few-time signature)

| leaf | target μG | best Lean statement | its open hypotheses | numeric evidence |
|---|---|---|---|---|
| P1 `three` | 1,870.231 | `byGrid`, main (`src/Uniform2754ChainThreeGrid.lean:184`, merged at 211d92210; checklist 2.1.3) | `Menus`, `cap` (per cell grid sum ≤ cap), `bound` (overrun ≤ reserve) | saved per-cell tables rounded up, cell for cell (exact sum 1,870.230648312717); the 1,500 cell prices from a floating-point computation not reproduced and not public; `jointcover_*.cpp`, cited here before, is an unrelated computation (24 Dec) |
| P2 `complete` | 376.549 | `complete`, main | `Paid i` for each of 25 rows | not identified |
| P3 `incomplete` | 508.130 | `checkedInvoice`, main | `hasPrices`; a `CellCheck` per active cell | D1 generator `tools/d1_tariffs.py` |
| P4 `late` | 1,144.000 | `weightedLateClosed`, public branch `bramcohen/w6-late-assembly` | stated without hypotheses on that public branch; unverified, its last isolated build was not sound (checklist 2.1.1) | 66 direct prices replayed independently |
| P5 `retained` | 1,069.326 | `batchedRetained`, `bramcohen/w7-warm-midpoint` | `Current`, terminal ≤ 117.578906 (`Due guide E` is closed on main by `Radius.tenDue` / `prunedDue`, deck identity unchecked; checklist 2.1.2); proves warm 958.920, not 951.624 | warm generators under `generators/warm/` (not found, to be traced) |
| P6 `deep` | 1,012.982 | `deep_of_accounts`, `bramcohen/w5-owner-followups` | eleven named premises (`src/Uniform2754OrderedDeepAccounts.lean:60` on that branch, read 24 Dec; `archive/ROADMAP.md` 2a says ten) | not identified; every literal supplier on main is conditional (1,361 to 1,968.1; none reaches 1,012.982; checklist 2.1.6) |

The budget arithmetic over these targets is proved (`batchedRoom`): 247.423 μG unallocated, against the 6,237.84 pool of `pooledBoth`; against the 5,765.19 pool of `fundedRun21` the same targets are 225.23 μG over (docs/TOP_OF_CHAIN.md, section 4); `allPagesFit` on `main` gives the 6,237.84 pool, not wired to the top.

Block structure. `BLOCK_STATE.md` defines one block form (entry state, arrivals, thinning,
fold). Terminal and Warm use it. Three-roles, Late and Incomplete were not mapped to it.
The fold across blocks is evaluated row by row and re-checked by the kernel; there is no
single linking theorem. A skeleton in the intended shape would replace P1 to P6 by: one
`block_le` per block class, and one `row_le` that folds it. That restatement is not done.

### Reduction (R)

Fields of `Screen` (`Alias29ColumnScreen.lean:18`), with what `bramcohen/amine` has written:

| sub-leaf | field | written | numeric evidence |
|---|---|---|---|
| R1 | `D`, `includes`: the query set contains everything the images can ask | no | none |
| R2 | `setup`, `keys`, `lower`, `prior`: sampling matches the original | `factory` for `setup`; `Replay.extPrior` (`Alias29ColumnBranching.lean:21`) is exactly `prior`, given R1 | none |
| R3 | `other`, `pos`, `bound`: queries outside the search are paid for | assumed | the number only: `Stopped.budget` proves `extras Q ≤ 2.791/2^128` on main; nothing checks that it is the right number |
| R4 | `laws` | assumed | none |
| R5 | `traces`: the abstract game dominates what the images do | assumed for a stake whose average dominates; per key that is a different quantity from the payoff | none |
| R6 | `rest`, `small`: the two loss terms fit their budgets | assumed | none, including the player-path exception q·2^-128 |

Evidence column per Amine's search of 23 December: every `.py`, `.sh`, `.md` and `.csv` on
`main` and his branch for the six quantities involved, and a read of the four
`generators/alias29*.py` scripts. Nothing was run. No script mentions any of them.

**Open gap in R5.** `Screen.traces` is per key. The written work bounds an average. Amine's
reading: an average that dominates cannot be turned into the per-key statement, because the
stake at a key has no relation to the real game at that key. Two ways out, neither proved:

- (a) a new per-key statement: the real game's chance at `k` is at most
  `stake k - gap k - exceptional k`;
- (b) change `Screen` so the premise is an inequality between averages. The one theorem
  that consumes `traces`, `Ledger.stoppedTop`, splits keys into strong and usable per key,
  so that step would be redone on averages. Not checked to be possible.

**W2's paper argument for R5 (23 December, not compiled, not yet checked by a second reader).**

1. Way (a) is false except in a degenerate case. The actual payoff at a key depends only
   on the seed `z` (`Kernel.actual` integrates a new `sampleCell`). The stake at a key
   depends on the other coordinates too, and is 0 when the option coordinate is `none`
   (`DueAt.optionPay none = 0`). `Screen` quantifies every key, so per-key domination
   would force the actual payoff to be 0 for every seed.
2. Way (b) works without touching `Ledger.stoppedTop`. Add three fields to `Screen`: a
   target `T : K → ENNReal`, `E[T] ≠ ∞`, and `E[A] ≤ E[T]` under the same extended law.
   Replace `A` by `T` in `traces` only, threaded through `Screen.audit`, `Audit.reduce`,
   `Reduction` and `Ledger.security`. Take `T` = the stake. Amine's branch already has the
   three pieces: `actual_le_stake`, `stake_avg_ne_top`, `externalSearchBound_target`.
   `stoppedTop` is then invoked with its parameter `actual := T`.
3. Sign correction to this document: covering `A` by a charged amount `C` needs
   `A ≤ C + gap + exceptional`, not the inequality printed under (a) above.

State of R5 after this (2,755-era statement over `Screen` / `traces`; for the current top see checklist 2.4.2 and TOP_OF_CHAIN sections 9-10; "R5" here is this reduction step, not the checklist's R5 `deep`): route chosen on paper (b); the per-key charge of the stake itself
(`Charged … (T − gap − exceptional)`) is still the assumed premise `traces`.

Amine's second read against the sources (23 December, nothing compiled): step 1 checks,
line by line (`Kernel.actual` depends on the key only through the seed; `optionPay none
= 0`; `traces` quantifies every key). Two refinements:

- The corrected per-key statement, `stake k − gap k − exceptional k ≤ chance k −
  extraRetry k`, is not refuted by step 1, because at `none` keys its left side is 0. It
  is unproved, as is the side condition `stake k − gap k − exceptional k ≤ 1`.
- (b) relocates R5; it does not make it free. The content is one inequality in averages,
  `E[actual] ≤ E[chance] + E[gap] + E[exceptional]`, plus the priced witness `Charged`
  asks for.

**R5 as it then stood (2,755-era; see checklist 2.4.2), one line:** prove `E[actual] ≤ E[chance] + E[gap] + E[exceptional]`
for the actual player, with `E[gap]` and `E[exceptional]` inside their budgets.

**R5 content: W2's paper argument (23 December; unreviewed; not in Lean).** It answers
the one-line statement above, with a changed `traces`.

1. *From the projected rectangle to the raw game.* For a fixed lower seed and a
   nonnegative reward, `Column.cell` vanishes on invalid rectangle cells, so
   (`RootGameQuotient.generic`, `Column.orbit`) the rectangle average is a factor ≤ 1
   times the uniform-label paid-score average. Reversing `ColumnLaw.rawTransfer` by
   minimum fibre counts gives `E[actual] ≤ D·E[raw realPay]` with
   `D = [(1 − 131/2^64)^21549 · (1 − 2^-128)]^-1`, and `D·biasFactor < 1 + 2^-42`.
2. *The chance.* Condition on the released plant `U` with its exact masks. Define
   `chance(U) = min(1, E[1{signal or protected output} + Σa | U] + retry(U))` on usable
   keys and 1 otherwise, clipping after averaging. By first discrepancy and the hidden
   prior union, `E[actual] ≤ D·biasFactor·(E[chance] + q·ε)`,
   `ε = 17·2^-256 + 4·2^-272`.
3. *Chance against the charge.* For each `U` and any fixed permitted row, terminal
   replay, `visibleEV`, `RootMainBad.point` and the R6 induction give
   `chance ≤ E_C[J(P_C, row)] + retry`, `J` the expected `Stopped.charge`. The row is
   selected from `f, q` before averaging `C`. Fixed-row strong/usable estimates and
   `Refined.blend` then give `E[chance] ≤ reducedTier·allowanceAt q + 2^-160 + 2^-348`.
4. *Budgets.* A constant `gap = 2^-40·q·2^-127` suffices and `exceptional = 0`; both are
   inside `lossCap` and `residualBudget`.

What it does not do: it does not produce the current per-key `Charged`, because
`inf_row E_C[J]` need not be at most `E_C[inf_row J]`. So `traces` is replaced by this
averaged fixed-row bound; "unchanged `stoppedTop` through the stake alone" stays
unjustified. It requires the actual plant, descent and compiler, the masks, and the
fixed-row estimates.

Second read of step 1 (Amine, same day, reading only). The factor-at-most-1 half looks
available: `Column.cell` vanishes on invalid cells, `Column.orbit` is exact, and
`RootGameQuotient.generic` gives the guarded sum; the equivalence of its guard with the
cell's column bound was not traced. The minimum-fibre reversal is **not on main**: every
transfer lemma there is one-sided with a maximum fibre ratio (`Fiber.transfer`,
`maxRatio`, `rootBound`). Step 1 needs three new statements: a lower fibre count for
decode, one for reduce, and a reverse transfer lemma. The constants `131/2^64` and
`2^-128` were not checked.

Implementation note from W2 (for the Lean stage, not now): in `Alias29ColumnStopped:39`,
strengthen `splitRisk` to an infimum over `L`, permitted and `w` of `splitBill`; keep the
old inequality as a lemma; `allQueries` then proves the mixed bound and only
`ColumnPosted:70` needs the bridging lemma. No row is threaded through the numeric proofs.

Block-matrix test, size only (W2, not run): 78 load × width cases; the existing kernel has
250,432 mask entries and a peak of 23,048 prefix coefficients; a dense ordinary transfer
is about 11 million combinations per word per case per continuation state before
sparsity. No defensible runtime estimate until the repair, ordered and guard continuation
state is specified.

#### The reduction as thirty numbered lemmas (math-stage deliverable)

W2, 23 December: `Alias29ReductionChain.md`, private branch `bramcohen/w2-reduction`,
commit `f32065e82` (private repository, branch bramcohen/w2-reduction), beside the `Alias29Game*.md` notes it draws on. Source review only;
no builds; unreviewed when written (since then lemmas 17, 20, 23 and 24 second-read, checklist 2.2.7). It proves the counted inequality
`Pr(W) ≤ 2^-132 + (Q−2)·2^-127 ≤ Q·2^-127` conditionally on the ledger and on the
physical obligations, with the per-key `Screen.traces` replaced by an averaged
fixed-row bound. Status is W2's own marking; "redo" means the lemma text says some part
must be redone or rechecked for 2,753.

| # | field | lemma | status | for 2,753 |
|---|---|---|---|---|
| 1 | R1 | finite domain | written | redo |
| 2 | R2 | eager law | Lean | reuse |
| 3 | R2 | top schedule | Lean | redo |
| 4 | R3 | miss | written | redo |
| 5 | R3 | partition | new | reuse |
| 6 | R4 | seven joint laws | Lean | redo |
| 7 | R1/R5 | plant placement and release | written | redo |
| 8 | R4 | identify the actual masks | written | redo |
| 9 | R5 | search uniqueness | written | redo |
| 10 | R5 | signer release dependence | written | redo |
| 11 | R5/R6 | field release | written / new | **open** |
| 12 | R6 | raw packet variant | new | redo |
| 13 | R5 | oracle separation | written | redo |
| 14 | R6 | first touch | written | redo |
| 15 | R5 | compile the whole trace | written | redo |
| 16 | R6 | ordinary slot bounds (the typed table) | written | redo |
| 17 | R6 | multi-call outputs | written | redo |
| 18 | R5 | first discrepancy | written | redo |
| 19 | R5 | accepting verifier descent | written | redo |
| 20 | R5 | average reward | new | reuse |
| 21 | R5 | terminal replay | written | reuse |
| 22 | R5 | visible transport | Lean | reuse |
| 23 | R6 | fixed-horizon induction | written | reuse |
| 24 | R5 | mixed row comparison | written | reuse |
| 25 | R5 | price the mixture | written | reuse |
| 26 | R5 | strong proof interface | new | reuse |
| 27 | R4/R5 | blend | Lean | redo |
| 28 | R5 | projected interface, optional | new | redo |
| 29 | R6 | close the average | new | redo |
| 30 | R | conclusion | written | redo |

Counts: 30 lemmas; 5 proved in Lean, 18 written in earlier notes, 6 new today, 1 mixed.
9 reusable as they stand; 21 carry something to recheck for 2,753; lemma 11 is open
there (the largest-digit count). Lemma 28 is optional: the direct raw route (lemma 30)
needs no reverse transfer, which removes the three new fibre statements Amine listed.

Second read of lemmas 20 and 24 (Amine, 23 December, reading only). Both hold as written
given their dependencies. Lemma 20: clipping after averaging is the safe order
(`min(1, E Z) ≥ E min(1, Z)`), and its content is bookkeeping; the obligations sit in
lemmas 14 and 16–19. Lemma 24: the quantifiers are right and no interchange is hidden;
averaging over `C₀` with the row fixed is linear, and the existing proofs already use one
row chosen from `q` alone (`Alias29ColumnLong.lean:38`, `Alias29ColumnShort.lean:55`). It
confirms why the per-key `Charged` cannot follow: there the infimum is inside. Four
points to confirm with W2:

- (a) the chain's `chance` has no retry term and lemma 27 gives `tier·t + 2^-160`, where
  the Lean bill adds `extraRetry` and `2^-348`; the retry loss must be paid somewhere;
- (b) lemma 26 needs the law of `C₀` given `U` as a finite law with rational weights;
  not checked that this covers player coins and answer tables;
- (c) lemma 22 needs equality of screened answer laws for the typed game, which is where
  the physical obligations enter;
- (d) lemma 29's `E[chance] ≤ 2q·2^-127` is looser than needed, harmless;
  `D₀·biasFactor < 1 + 2^-42` holds by his hand estimate.

#### The 2,753 upper trees as thirty-one numbered items (math-stage deliverable)

W2, 23 December: `Uniform2753UpperChain.md`, private `bramcohen/w2-reduction`
`ffdd9c6a7`, companion to the reduction chain. Paper review of the private
`Uniform2753*.lean` sources; no builds; availability on public main and compilation not
assumed. Shape:

- 28 of the 31 items cite Lean proofs in the private sources (word counts and law,
  search failure, match counts, reduced inputs, fresh joins, collisions, two passes, list
  aggregation, layouts, placement and failure laws, the HT3 top search, codec, and the
  conditional endpoints). 3 are written today (release prerequisite, whole-tree
  alternative, evaluation estimate).
- 8 items name a **missing** candidate-specific witness: the owner source (4), two
  passes (9), simultaneous families (14), instantiating coverage for the top (18),
  conditional binding (21), lower prices (22), the sampled endpoint (25), and the
  whole-tree alternative (30).
- Two endpoints exist, neither closed. `Pooled:27` bounds success in a sampled
  experiment under two explicit mean comparisons, and is missing tables and physical
  alignment, top inputs, joint prices, executions and receipts. `PhysicalRows:32`
  targets the machine certificate by the service route, with receipts that must target
  the installed trial. Neither constructs the required physical rows.
- Item 23, the abstract game for 2,753, still assumes `Comparison`, the gap bound and
  `actual ≤ 2^-132 + biasFactor·E[amount]`. The averaged argument of the reduction
  chain needs a bridge to that interface or a different consuming theorem.
- Item 22: with the 2,753 budget the particular quote with `high = 1011.982` has room of
  about 584.63 μG (`reserve2753`, `src/Uniform2753Budget.lean:13`, at deep 1,011.982, one μG below `batchedDeep`), conditional on the same six price inequalities (247.42 after the batched targets, proved by `batchedRoom`; docs/TOP_OF_CHAIN.md section 4).

W2 also settled Amine's three points in the reduction chain: retry is paid only in the
first-touch term `q·ε` and `extraRetry` is unused; the finite law is
`Counter92.represented` on the joint `(U, C₀)` restricted to `U = u` and renormalised;
the screened answer laws come from private `Alias29ColumnTiers:32-39`.

#### The join: one security theorem for 2,753 (proposed statement)

W2, 23 December: `Uniform2753ReductionJoin.md`, private `bramcohen/w2-reduction`
`4577e9398` (private repository, branch bramcohen/w2-reduction). A proposed statement, no compilation claim. Recommendation: build on the
reduction chain's final lemma (R30), not on either upper-chain endpoint, because those
need receipts at a particular installed trial that the averaged argument does not
produce. The upper chain's outer machine-certificate step is reused once this theorem
supplies `IdealSecure`. Conclusion: `Pr(W) ≤ 2^-132 + q·2^-127 ≤ Q·2^-127`. Six inputs
(R = reduction chain, U = upper chain):

| # | input | supplied by | open |
|---|---|---|---|
| 1 | keygen floor: every keygen costs ≥ 3 | `Flight.keyFloor` given `s.key = Crown.keygen` | that equality for the delivered scheme |
| 2 | prices: the public `Alias29ExternalLedger` ledger (pool ≤ 22,400, high ≤ 3,200, mean ≤ 40,000/10^6, shares, local coverage) | consumed by R25–26 | the six price inequalities and `Checks store`; the ledger construction itself is on main and carries if the block interface is unchanged |
| 3 | experiment and top: finite eager realization, release variable with `Pr(¬H) ≤ 2^-132` | R1–5, U16–19 | domain, physical top replay, placement; public aliases generalised to 2,753 sizes |
| 4 | masks: the seven joint bounds under the unconditional law | U1–15 | physical owner, placement, early lists, failure identification (R7–8) |
| 5 | physical comparison: `Pr(W ∩ H) ≤ E h + q·ε + e` | R7–20 propose it; U20–21 partial byte binding | release control, signer dependence, first discrepancy, verifier descent, charging every exception |
| 6 | fixed-row domination: `h(U) ≤ E_ν J(…)`, row chosen before averaging | R21–24 | concrete compiler, terminal replay, typed transition laws, the R23 induction |

Not needed: the per-key `Charged`, the rectangle reversal (R28), a second retry debit.
The submission certificate additionally needs `Runs` and the machine resource bounds.

**The price interface: raised by the join, then withdrawn by W2 the same hour; the lead
checked both citations on main (`dd3892245` (not found, to be traced)).** The connection exists.
`ChainDetailed.pooledBoth` (`Uniform2754ChainDetailedLedger.lean:52`) takes
`Checks store`, `ClosedHigh.Screened lo hi`, `hi ≤ 2732.58277` and
`lo + hi ≤ 6237.8397285` and gives a room with `Fits`; `Ledger2754.unscaled`
(`Uniform2754FinalReserve.lean:8`) turns that into the public `External.Ledger`. The
caps are exactly those of U22. Both the low and the high prices are few-time-signature
prices (high means heavy loads, not hypertrees), so they carry to 2,753 verbatim **if the
interface the blocks see stays fixed** (ticket law, positions, coverage, caps); what must
be established anew is the physical masks and the decoder. `Checks store` is `Small.Panel.allPages`
(`Uniform2754SmallPanelComplete.lean:51`), no hypotheses; its closure imports excluded tables (`tables/EXCLUDED.csv:267-280`).

**The fixed-row price bound is already a theorem on main (W2; statements checked by the
lead on `dd3892245` (not found, to be traced), `src/Uniform2754FinalSchedule.lean`).** With `Fits room` and
`0 ≤ room + gain`, and `1 ≤ q ≤ 2^127`:

- `strongSchedule`: there exist `L` and a row `w`, permitted, such that for every strong
  key and every adversary, `quote q v.game a L w ≤ allowanceAt q`;
- `weakSchedule`: there exists a row `w` such that for every usable failure set, input,
  adversary and `n ≤ 2^41`, `quote + retry ≤ 3·allowanceAt q`.

Here `quote` is the sample expectation of `Stopped.charge` at a fixed row, which is the
charge `J` of reduction lemma 24, and in both the row is chosen **outside** the player.
So join inputs 2 and most of 6 collapse to: `Fits room`, `0 ≤ room + gain`, and a proof
that the physical payoff is at most that quote. No `splitRisk` rewrite and no conditional
rational law are needed beyond averaging a uniform inequality. Type note: the frozen
2,753 design uses the 2,754 digest (`K = 4379`, `T = 98791`), so the games to use are
`Strong2754.Spec.game` and `Wide.Scan2754.game`, not the 2,755 decoder.

**The averaged top theorem is on main too (W2; statements checked by the lead on
`dd3892245` (not found, to be traced); read, not rebuilt).**

- `Small.Panel.allPages` (`Uniform2754SmallPanelComplete.lean:51`) proves `Checks store`
  outright over excluded tables (the store route pulls in 290 excluded modules, 114.67 MiB; no fresh-clone build; checklist 4.4), and `allPagesFit` (`:53`) gives `∃ room, Fits room ∧ 0 ≤ room + gain` from
  only `ClosedHigh.Screened lo hi`, `hi ≤ 2732.58277` and `lo + hi ≤ 6237.8397285`. So
  the price side of the join has one open input: `Screened` at those caps.
- `Final2754.underAverage` (`Uniform2754FinalAveraged.lean:44`): given `Fits`, the gain
  condition, `3 ≤ Q`, `Q − 2 ≤ 2^127`, `Laws keys fail`, a `Comparison`, a loss bound
  `E[gap] ≤ (Q−2)·perAction`, and `actual ≤ 2^-132 + biasFactor·E[amount]`, it concludes
  `actual ≤ Q·2^-127`. `perAction` is exactly `17·2^-256 + 4·2^-272`, the chain's `ε`.
  Its `Comparison` asks, per key, `amount k ≤ cost(L, w) + gap k` **for every permitted
  `L` and every row `w`**: the row is outside, so this is the averaged form, not the
  per-key infimum.
- `mixed_horizon` (`Uniform2754FinalOuter.lean:49`) is the same conclusion from pointwise
  payoff bounds.
- The 2,754 decoders `normal_decoder` / `rare_decoder` are on main
  (`Uniform2754TransportBottomDriverOuterDecoder.lean:30-38`).

**So the single security theorem for the lower-block side exists on main, and the join
reduces to supplying four things to `underAverage`:** `Screened` at the caps (prices),
`Laws` (the upper-tree failure laws), `Comparison` with `amount(U) = Pr(W ∩ H | U)`
(the physical observation equality: the paper reduction), and the two outer bounds
(`loss`, `top`). (Re-audited 24 Dec: `Comparison` and `loss` are discharged on main at the old point and `top` is reduced to `okRun` and `ideal`; `Laws` and `ideal` are closed in `fundedResampled21`; checklist 2.4.2.) This replaces the six-input statement above as the target.

W2's ruling on the Lean skeleton: rebase its security leaf onto `underAverage` (namespace
`External.Strong2754`), keeping `batchedFit` and the certificate shell and passing the
fit directly; the present leaf goes through `unscaled.screened` and a `Screen`. One
distinction to keep: with `amount(U) = Pr(W ∩ H | U)` the loss input needs
`E[(amount − chance)₊] ≤ q·ε`, so the exceptions of reduction lemma 20 must stay as
conditional nonnegative charges until after clipping; a difference of means alone is not
enough. If only the global form survives, `mixed_horizon` with `pay = chance` works
directly.

**The join, final form (W2, `Uniform2753ReductionJoin.md` (private repository, branch bramcohen/w2-reduction) at `ed23a3b8e`, with
`Uniform2753FinalMap.md` (private repository, branch bramcohen/w2-reduction) and `Uniform2753PriceBridge.md` (private repository, branch bramcohen/w2-reduction)).** Target:
`External.Strong2754.underAverage`, unchanged. Per adversary and `3 ≤ Q` and `Q − 2 ≤ 2^127`:

| # | input | how | still to supply |
|---|---|---|---|
| 1 | `Screened` at the caps | `allPagesFit`; no separate ledger witness | the six prices simultaneously; that the block, digest and rate laws are the unchanged 2,754 ones |
| 2 | `Laws` | keys sample the unconditional release `U` (with `H` and masks `F`), `fail U = F`; R1–8, U1–19 | domain closure, owners, lists, trial replay, prior and support agreement, physical failure identification (at the old point closed in `fundedResampled21`, `trees := fixedForest`; checklist 2.4.2) |
| 3 | `Comparison` | `amount(u) = Pr(W ∩ H \| U = u)`, `n = 0`; chance ≤ conditional mean of `quote` for every permitted row; R20–24, R26 | legal compiler, typed sample and decoder agreement, terminal replay, grouped induction (at the old point discharged on main by `physicalNet`; checklist 2.4.2) |
| 4 | loss and top | `gap = E[D \| u]` with `E D ≤ q·ε`; `Pr(¬H) ≤ 2^-132` | release control (U29–33), signer dependence, first discrepancy, byte binding, verifier descent (at the old point `loss` discharged by `mean_gap_le`, `top` reduced to `okRun` and `ideal`; checklist 2.4.2) |

The twelve `Final*` modules on main all conclude `actual ≤ Q·2^-127`; ten are consumers
of the two definitions. The highest is `fundedMessages21` (checklist 2.4.2); `Run21.fundedRun21` reaches the actual `candidateRun`
experiment, needing execution receipts, `LocalMatches` and an ideal-to-observed mean (closed above it in `fundedResampled21` by `refreshedMean`),
and uses a different pool cap (5,765.18678). None proves the physical hypotheses for a
new layout. So: `underAverage` directly.

The public ledger field by field (Amine, same day, reading only), for what carries to
2,753:

| field | statement | tied to |
|---|---|---|
| pool | `a + d ≤ 22400` | budget constant; the 2,754 margin `scale = 4379/4002`, `gain` |
| hd | `d ≤ 3200` | budget constant |
| mean | `g.sumFee linearFee ≤ 40000/10^6` | the grid (three tiers, 28 indices), constant 40,000 |
| reg | `g.sumFee directFee + reserve ≤ a/10^6` | the grid; holds by definition (`ring`) |
| hc | `c.pooledCost + 2/10^16 ≤ d/10^6` | the heavy caps (`npos`, `Zm`, `remainder`, `acc·2^127`), `pad` |
| nx, ny | scores nonnegative | nothing, in form |
| localPrice | `regular ≤ x.score + y.score` | the 44 slots, guard terminal, the ticket type; holds with equality, split at `n = 28` |

Everything a field is tied to is a lower-block object (grid, slots, loads, caps) or a
budget constant; none mentions tree-path digits or hypertree widths. The one thing to
watch is the ticket type, which follows the digest parameters. Not read: the values of
`npos`, `Zm`, `remainder` and the definition of `physical`.

Where the upper trees enter `underAverage` (Amine, same day, reading only). Only through
four definitions in one old file, `src/MomentKeyMass.lean`, reused unchanged by the 2,754
modules:

| definition | content | 2,753 |
|---|---|---|
| `Failures` | four sets of positions: `leaf`, `branch`, `suffix`, `top` over `Fin 512 × Fin 992 × Fin 512 × Fin 412` | the leaf counts 512 / 992 / 512 / 412 are the same in the 2,753 design, so the types carry |
| `strong` | set sizes ≤ 614,407 / 82 / 2 / 0 | to recheck |
| `usable` | set sizes ≤ 614,407 / 145 / 12 / 5 | to recheck |
| `Laws` | seven `Joint` bounds: every `k`-subset of positions lies in the bad set with probability ≤ `d^-k`, with `(d, k)` = (2^19−1, 110), (2^23−1, 58), (2^28−1, 3), (2^34−1, 1), (2^23−1, 121), (2^28−1, 13), (2^34−1, 6) | the numbers `d` come from the per-tree search failure rates, which change with the word rule and moduli: **the one input to re-derive**, with `strongMass` and `usableMass` re-proved |

Everything else in the statement (`Comparison`, the costs, `quote`, `Input`, `Fits`, the
gain, `perAction`, `biasFactor`, the `2^-132` term) is lower-block or budget. Candidate
supplier of `Laws` for actual keys: `Keys.laws` (`src/Alias29ColumnKeyLaws.lean:40`), closed in `fundedResampled21` with `trees := fixedForest` (checklist 2.4.2); how `forestBound` (`Uniform2754FinalForest.lean:32`) relates is not
read. One point Amine could not settle: whether `Site`, `width` and the 44 slots inside
`Event.regular` are lower-block quantities (the names suggest so).

Decode and reduce lower counts (Amine, same day, reading only): the smallest fibre of
`decode` has density at least `1 − 65/2^64` and of `reduce` at least `1 − 2^-128`, so both
constants in the chain hold; the hand arithmetic cross-checks against `rate` in
`Alias29ColumnRaw.lean:26`. Neither lower count is in the repository; each is a mirrored
injection of an existing upper-bound proof. The guard equivalence is settled by
`Bucket.inRange`.

Second read of lemmas 17 and 23 (Amine, same day, reading only): both check out. `b₂`
and `b₃` are exactly `leafRate` and `rootRate` of `Alias29ColumnStage`; the total is about
12.95 against the claimed 16. The induction of lemma 23 closes as stated and the initial
value equals `Stopped.cost x q`. One small lemma is missing from Lean for the grouped
step: for `s = 1 − x + f`, `s^k − (1−c)^k ≤ k·f`. Four of thirty lemmas now second-read
(17, 20, 23, 24).

#### Where the upper trees are (reader's trace, 23 December; statements read, nothing built)

- **The leader's 17 vendored modules contain no hypertree theorem.** They bound an abstract
  search game. Merkle and WOTS appear only as per-query cost rows (`tagCost`) and every
  non-message query is one constructor, `Adv.other`. Their top theorem
  (`ideal_secure_maxform_r97_avg_2899`, `DetFMBridge2899.lean:283`) leaves three hypotheses
  open (`hoth`, `hMF`, `hC2`). Their scheme-level reduction is not vendored here.
- **We reuse their game and coupling lemmas, not their bound.** Cited from our side:
  `detGame_eq_blind`, `detFMHyp_of_adaptiveEarlyHit`, `detBad_imp`, `XkT_prob_eq`. Not used:
  their max-form theorem, `tagCost`, the WOTS hit bounds, `MaxFormHyp`, `Cov2Hyp`.
- **In our chain the upper trees enter only through `Screen`.** Not through the Ledger (no
  tree type in it), and through the game only as one constant (`Alt131.c`).

| `Screen` field | changes if the upper trees change and the few-time signature does not |
|---|---|
| `D`, `setup` | yes: `tr 3`, `siteBook`, `book`, 21,549 sites |
| `includes` | yes: the footprint of the scheme's queries |
| `other`, `pos`, `bound` | yes: the rates in `otherExtras` |
| `prior` | only through `D` |
| `laws` | yes: the failure index type is `Fin 512 × Fin 992 × Fin 512 × Fin 412` |
| `traces` | yes, through the plan, reward and thresholds |
| `rest`, `small` | constants only |
| `hn` | no |

The right-hand column is the reader's inference from the types, not a proved statement.

Amine's finer split of the same fields (23 December, from names and definitions, nothing
compiled). U = upper-tree shape, F = few-time signature or message hash, G = neither:

| field | U | F | G |
|---|---|---|---|
| `D`, `includes` | `siteBook`, `book` | message queries `msg r m`, secret-address queries `secretAt sk m` | |
| `setup` | all (`Tree.plan`) | | |
| `keys`, `lower`, `prior` | the draw (`policyAt` on a cell) | | the proofs of `prior` and `extPrior` |
| `other`, `pos`, `bound` | `leafRate`, `rootRate` inside `otherExtras` | | the statement; the `Q/2^256`, `Q/2^330` terms |
| `f`, `laws`, `u` | settled by Amine: the four failure sets are nested tree positions (`Fin 512 × Fin 992 × Fin 512 × Fin 412`, 412 = top-tree leaves; `ringQ` is a node merge). The seven thresholds and the caps in `strong`/`usable` move with the trees. All four coordinates are tree-path digits (mixed radix 512, 1024, 512 by layer fan, `Alias29ColumnFamilyLayout.lean:22-24`); the few-time signature sits at the leaf the path reaches. Nothing in them is a position inside the signature | | |
| `traces` | masks (undecided) | `Stopped.Comparison`, the signing game | |
| `rest` | `residualBudget`, a tier constant | | |
| `small` | | `lossCap`, the player-path term | |
| `hn`, the range of `Q` | | | all |

No field is few-time-signature only. Redone for different upper trees: `includes`
(`siteBook`, `book`), `setup`, `keys`, the Stage numbers and `residualBudget`.

Upper-tree material that exists on `main` but is in the import closure of none of
`Ledger.security`, `Ledger.screened`, `Ledger.direct`: `Alias29Sr*` and `Alias29Tree*`
(25 files, the nested search model), `Uniform2754Calls*` (28 files, call and work moments
for "the signing top and the three intervening hypertrees"), `Uniform2754Images*` and
`Transport*` (69 files, image soundness and charges). `factory` builds the `setup` field
but `Screen` does not import it.

So there was no hypertree leaf to state on 23 Dec; checklist 2.3 now carries it (24 Dec). A skeleton in the intended shape needs R split
into: (R-top) the statements about HT0 to HT3 that produce `setup`, `includes`, `laws` and
`bound`, and (R-fts) the comparison `traces` with its loss terms.

### Images (I1 to I6)

No statement of any field exists for the candidate, but whole-run theorems about the images
do (Dan's reading of 23 December, `seam/FIELDS.md` (private repository, branch danieljperry/uniform2754-d1end) on his branch; `keygenPhysical` checked
by the lead at `Alias29SrVerified.lean:25`). Statements were read, not proof bodies.

| image | whole-run theorem on main | gives | open |
|---|---|---|---|
| keygen | `keygenPhysical`, no hypotheses (2,755 only; closure includes excluded modules, no fresh-clone build; checklist 3.7) | output = ideal key; compressions ≤ 491,162; cycles ≤ `Cycles.keygen` < 2^36 | nothing for termination beyond a short corollary |
| sign | `SignPhysical.run` (`Alias29SignPhysical.lean:29`) | output = ideal program; compressions = ideal's; cycles < `CYCLE_LIMIT` | hypothesis `Links` for the initial sign state. Corrected 23 December (Dan): `Shared.links` (`Alias29TreeCommon.lean:69`, main) concludes it, given `Shared` (from `sharedPhysical`), `attempts` and `guard` |
| verify | none | three section theorems only (520 cycles, 119 steps, 283 steps / 397 cycles) | the whole run |

Per field:

| leaf | keygen | sign | verify |
|---|---|---|---|
| I6 termination | proved in substance (2,755 image only) | conditional on `Links` | absent |
| I3, I5 verification cycles and compressions | n/a | n/a | absent; no `C` chosen; gates at 2,753: `C ≤ 550,600` and ≤ 2,258 blocks (2,752: 550,400 / 2,257; 2,755: 551,000 / 2,259; checklist 3.5, 3.6) |
| I2 compression budgets | (2,755) deterministic bound 491,162 is above `BUDGET_KEYGEN` 395,263, so a moment statement is needed; none exists | (2,755) numeric certificate exists (`moment_lt`), expectation statement absent | n/a |
| I1 completeness | keygen success proved (2,755) | matches ideal under `Links` | no statement that verify accepts what sign outputs |

**Sign and verify, field by field (Dan, `seam/LINKS_VERIFY.md` (private repository, branch danieljperry/uniform2754-d1end), `60acf4ed9`; statements
only; the lead verified `Shared.links` on main and nothing else).**

Sign. `Links` has three fields: `tree`, `attempts`, `guard`.
- `tree`: `sharedPhysical` (main, no hypotheses; 2,755 only; its closure includes excluded modules, no fresh-clone build; checklist 3.7) through `Shared.links`.
- `attempts`: generically from `Contracts.implements` (main), from a record ending in `PackOk`.
- In the private tree, not on main and never built by the lead: `Alias29HtsLink.connection`
  concludes the full `Links` from `SparseHtSignSpec` and `PackProof`; `HtsFull.sign_run`
  proves the first with no hypotheses; `RetainLinks.links` discharges `guard`; and
  `HtsProgram.throughPack` states the whole sign run from the single hypothesis `PackProof`.
- **`PackProof` is one routine:** `pack_sig`, entered with return address 5220, runs at
  most 80,000 steps and leaves exactly the formatted signature in the output buffer. No
  theorem in either tree concludes it.

Verify. 1,843 words, 30 labelled sections.
- 2 with a full step theorem (`check_hmsg`, `decode_hmsg_fields`), 1 partial, 1 located only, 26 with nothing.
- Of the 26, 8 share a label with routines proved for the sign image; those theorems
  are stated over an arbitrary image (`CodeAt`), so reuse needs only instantiation and the location lemmas (checklist 3.4, 24 Dec).
- By address about 377 of 1,843 words are proved; the core from `unpack_sig` to
  `fold_buf`, about 750 words, has no theorem.

So for the images: on main, sign's `Links.attempts` is open (ring exit, hypertree-sign run, `pack_sig`; checklist 3.7); via the private modules it is one routine short, in modules that must first be found and
built; verify is the large gap, and it carries three of the seven non-security fields.

Coverage by image, files with step theorems: keygen 8, sign 46, verify 3. The verify image
is the least covered and carries three of the seven non-security fields.

## What "reasonable confidence up front" needs, in order

1. A 2,753 `candidate` (fallback line): parameters and three images, with `admission`.
2. This file compiled, then re-pointed at that candidate.
3. Every "not identified" above replaced by a script and a margin, or by "no evidence".
4. P1 to P6 restated in block form, if the per-block statements are to be the leaves.
5. R split into an upper-tree part and a few-time-signature part, each stated.

After that, what remains is running and shrinking Lean.
