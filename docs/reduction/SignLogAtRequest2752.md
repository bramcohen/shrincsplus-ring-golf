# Paid-visit agreement (`AtRequest`) on the capped failure-log signer at 2,752

Scope: complete mathematical proof and transcription blueprint for the paid-visit
model–machine agreement obligation `Alias29.U2752.LogCap.AtRequest`
(`src/SignLogIndexedPaths2752.lean:18`) feeding `BootProof.paths`
(`src/SignLogIndexedBootPaths2752.lean:18`) and `BootPaths.actualCover` /
`RootPaths.actualCover` (`src/SignLogIndexedCover2752.lean:18–22`) on
`bramcohen/w10-logcap-owner` (`127e2c0807`, following `e94fbc8b42` and
`docs/reduction/CapCoverAudit2752.md` §3).

Every existing definition and lemma cited below is verified against
`127e2c0807`. Lean cost is designed up front: zero large `decide`, zero
per-instruction symbolic unrolling beyond windows already proved on
`w10-logcap-owner`, and small single-responsibility modules.

---

## 1. Target obligation and three structural interface fixes

### 1.1 Where `AtRequest` sits at `127e2c0807`

In `src/SignLogIndexedBootPaths2752.lean:18–26`, `BootProof.paths` reduces
`BootPaths sk m` (and hence `CapActualCover SignerLog.sub TargetStages.visit sk m`)
to two inputs:

1. `top`: for every `(h, rootPair)` with `evalWithAnswerFn h (root scanFull sk) = some rootPair`,
   a top-tree return state `tree` satisfying `BootProof.Returned sk m h rootPair tree`
   (`src/SignLogIndexedBootProof2752.lean:69`).
2. `paid`: given `Returned sk m h rootPair tree`, `OwnerStartup sk m h`
   (`src/SignLogOwnerFront2752.lean:16`), and
   `Started sk m h (evalWithAnswerFn h (startup sk m))`
   (`src/SignLogTargetMatch2752.lean:21`), a proof of
   `PaidProgress (tailEntry sk m) tree h (TopTokens.mark rootPair) (visit sk m)`.

By `SelectedPaths.paid` (`src/SignLogIndexedChoice2752.lean:38`) and
`AtRequest.selected` (`src/SignLogIndexedPaths2752.lean:28`), `paid` reduces to
producing `AtRequest (tailEntry sk m) tree v h mark` at
`entry := tailEntry sk m = initialState SignerLog.sub .sign (sk, m)`,
`v := evalWithAnswerFn h (startup sk m)`, and `mark := TopTokens.mark rootPair`:

```lean
def AtRequest (entry tree v : MachineState) (h : Hash) (mark : Mark) : Prop :=
  ∀ fs i j old, ScanAt entry tree h mark fs i j old → ∀ p t,
    selectPhys mark fs (answer entry h i) = some p → Paying old t i (answer entry h i) p →
    ∀ decoded w z c, Steps SignerLog.image t z c w → z ≤ 5833 → c ≤ 6058 →
      Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 w → HasCounts w →
      let T := (program v).S (saltAt entry h i) (answer entry h i)
      Reached h T p ∧ ComparedVisit h w T p 2794000000
```

Note that `LogCap.extra` (`src/SignLogCapReturn2752.lean:13`) and
`SignerLog.Scan.retryExtra` (`src/SignLogCapFrame2752.lean:42`) are definitionally
equal (`rfl`).

### 1.2 Three invariant gaps in current definitions (with counterexamples and fixes)

Before writing Lean for `AtRequest`, three exact invariant omissions in the
current `w10-logcap-owner` definitions must be fixed; without them, the raw
subgoals are mathematically false by explicit counterexamples:

1. **Startup hypotheses on `v` in the `AtRequest` producer theorem:**
   In `AtRequest entry tree v h mark`, `v` is a fixed parameter. `T := (program v).S r a`
   executes `(program v).ht2`, `.ht1`, `.ht0`, and `.owner` starting from `v`,
   reading `v`'s secret seed `[16, 24]`, saved HT3 authentication path and halfword
   path tables `[0x50040, 0x56700) ∪ [0xffb300, 0xffb3d0)`, DP count tables
   `[0x10000, 0x40000)`, `.rodata` `[0xff6000, 0x1000000)`, and packer zero-padding /
   omitted buffer `[0x70010, 0x710e0)`.
   * **Fix (zero signature change to `AtRequest`):** State the producer theorem
     `at_request` for `entry = tailEntry sk m` and `v = evalWithAnswerFn h (startup sk m)`
     with explicit hypotheses
     `(vCarry : Carry (tailEntry sk m) tree h (TopTokens.mark rootPair) v)` and
     `(vStartup : OwnerStartup sk m h)`.
     Both hold at `v` from `Returned.boot` (`src/SignLogIndexedBootProof2752.lean:81`):
     `owner_startup` (`src/SignLogOwnerFront2752.lean:22`) already constructs
     `OwnerStartup sk m h`, and `(boot_front ...).1` (`src/SignLogCapBootFront2752.lean:191`)
     already constructs `Ready (tailEntry sk m) tree h (mark rootPair) 0 0 v`, whose
     `.carry` field is `vCarry`.

2. **`56` physical memory words omitted from `LogCap.Carry`, `SavedWord`, and `LogCap.extra` (`retryExtra`):**
   `AtRequest` universally quantifies over every `old` satisfying
   `ScanAt entry tree h mark fs i j old`. When a visit succeeds on all four stages,
   the physical machine runs `Pack.strip` (`0x621c..0x69c8`, `src/SignLogPackValid2752.lean`)
   and tests `x10 ≠ 0` at `0x74ac` (`TailCode`, `src/SignLogOwnerFinish2752.lean:18`);
   if any of the `180` 24-byte triples at `[0x70000, 0x710e0)` exceeds its profile
   bound `Wire.Sig2752 k`, `Pack.strip` returns `x10 = 0` and jumps via `0x74b0` to
   the reject halt `0x136c` (`¬ Succeeds`). Two disjoint small word sets read by
   `Pack.strip` are never written during any paid visit and are currently omitted
   from `Carry` (`src/SignLogCapState2752.lean:19`):
   * **`52` zero-pad words (`PadWord`):**
     - `16` head pad words `HeadTrail.pads` (`src/SignHeadCells.lean:84`):
       `0x70010` (high limb of triple `0`, salt),
       `0x70c98, 0x70ca0, 0x70cb0, 0x70cb8, 0x70cc8, 0x70cd0, 0x70ce0, 0x70ce8`
       (limbs 1–2 of triples `134..137`, HT0..HT3 leaf nonces),
       `0x70cf8, 0x70d00` (limbs 1–2 of triple `138`, ring nonce; `Reveal.Opening`
       writes only limb 0), and
       `0x70d18, 0x70d30, 0x70d48, 0x70d60, 0x70d78` (limb 2 of triples `139..143`,
       HT3 opposite quotient and HT0..HT3 carries).
     - `36` path pad words `PathWire.pad m = 0x70d90 + 24*m` for `m : Fin 36`
       (`src/SignPathTriples.lean:15`, limb 2 of path triples `144..179`;
       `HT3.Output`, `Lower.Output`, and `OwnerPath.Output` write only limbs 0–1 by
       `pad_outside`, `src/SignPathPads.lean:16`).
     - *Counterexample without `PadWord`:* Setting `old' := old.setMem 0x70d90 1`
       preserves every current field of `ScanAt` and `launch`, yet when `(program v)`
       issues, `(triple 144).toNat ≥ 2^128 > 2^104 * pathRadix`, so `Pack.strip`
       rejects `w'` (`¬ Succeeds`).
   * **`4` HT3 root-quotient words (`5008, 5016, 5024, 5032`):**
     During the HT3 walk (`0x1b48 → 0x1c78`), `HT3.Output` copies
     `mem[5008 + off], mem[5016 + off]` (`off ∈ {0, 16}`) into triple `139`
     (`0x70d08, 0x70d10`; `src/SignHT3Path.lean:51`, `src/SignHeadValues.lean:43`),
     and `Pack.strip` requires `other p decoded < 2^62 * 190214365`
     (`HeadTrail.Inputs.top`, `src/SignHeadLimits.lean:29`). `BootFrame`
     (`src/SignLogIndexedBootRecord2752.lean:20`) already carries
     `tokens : TopTokens.Stored s rootPair` (`4992..5032`, including `.leftQuotient`
     and `.rightQuotient` equal to `Top.quotient rootPair.1, Top.quotient rootPair.2 < 2^62 * 190214365`),
     but `BootFrame.front` (`src/SignLogIndexedBoot2752.lean:34`) discards
     `5008..5032` by keeping only `frame.tokens.tokens` (`4992, 5000`).
     - *Counterexample without `5008..5032`:* Setting `old' := old.setMem 5016 (2^63)`
       preserves `ScanAt`, yet `other p decoded ≥ 2^127 > 2^62 * 190214365`, failing
       `Pack.strip`.
   * **Fix:** Define
     ```lean
     def PadWord (x : Word) : Prop :=
       x ∈ Signer.Scan.Attached.Route.HeadTrail.pads ∨
       ∃ m : Fin 36, x = Signer.Scan.PathWire.pad m

     def RootQuotientWord (x : Word) : Prop := x ∈ [5008, 5016, 5024, 5032]
     ```
     Parameterize `Carry` (or strengthen `Carry.tokens`) with
     `stored : TopTokens.Stored s rootPair` (together with `Top.quotient rootPair.1 < 2^62 * 190214365`
     and `Top.quotient rootPair.2 < 2^62 * 190214365`, from `SaveTop.selected d.bounds`)
     and `pads : ∀ x, PadWord x → s.getMem x = 0`. Include `PadWord x ∨ RootQuotientWord x`
     in `SavedWord` (`src/SignLogCapState2752.lean:58`) and in `LogCap.extra` /
     `SignerLog.Scan.retryExtra` (`src/SignLogCapReturn2752.lean:13`,
     `src/SignLogCapFrame2752.lean:42`), as well as `RetryAddress` (`L33`).
     - *Boot base case (`i = j = 0`):* `BootFrame.tokens` directly supplies `stored`,
       and `BootSpan (tailEntry sk m) (firstScan u_boot)` (`BootSpan.first`,
       `src/SignLogCapBootSpan2752.lean:33`) + `initialState_sign_getMem_zero`
       directly supplies `pads`.
     - *Frame preservation across every step:* `[5008, 5040) ⊂ [4992, 5120)` and
       `[0x70010, 0x710e0) ⊂ [0x6210, 0x80000)` are already disjoint from:
       `first_mem` (`[4096, 4160)`), scan/skip/restore/paying (`[4096, 4192)` and
       `[0x58000, 0x5f700)`), `decode` (`[4320..4376]`, `[5120..5168)`, `[0x18d0..0x1920]`,
       `[0x70000, 0x70008]`), `HT3.Output` (`HT3.Protected` + `pad_outside`),
       `Attached.Route.LowerCall.Safe` (`extra_safe` in `src/SignLogOfferSupply2752.lean:47`:
       `x < 0x2000` for `5008..5032`, `0x6210 ≤ x < 0x80000` for `PadWord`),
       `Handoff` (`extend_retry_frame` + `HeadTrail.blank` + `same_of_frame`), and
       `SignerLog.Scan.write` / `resume_steps` (`0x58200 + 8*k` and `[4096, 4160)`).

3. **Unprovable universal `Ring` premise in `compared_visit` / `all_choices`:**
   `compared_visit` (`src/SignLogIndexedComparison2752.lean:17`) calls `all_choices`
   (`src/SignLogCapChoices2752.lean:17`), which instantiates `choice_pair`
   (`src/SignLogChoicePair2752.lean:16`) at `After h old decoded p n k l`
   (`src/SignLogCompareReport2752.lean:16`). Because `After` retains only
   `Following retryExtra old decoded p n k l s ∧ readTarget s = t`, its fourth premise
   ```lean
   last : ∀ t s, Ring retryExtra old decoded p n k s → readTarget s = t →
     PairedStop h s (ownerStart v r a p t) 700000000
   ```
   universally quantifies over **all** states `s` satisfying `Ring`, forgetting that
   `s` was reached from `w` via `.ht2`, `.ht1`, `.ht0`!
   * *Counterexample to `last`:* Modify a valid `Ring` state `s` by setting
     `s_bad := s.setMem 0x70d80 (BitVec.ofNat 64 (2^63))` (corrupting an earlier HT3
     path limb in `[0x70d80, 0x710e0)`) or `s.setMem 0x70000 (BitVec.ofNat 64 (2^63))`
     (corrupting the salt limb). `s_bad` still satisfies `Ring retryExtra old decoded p n k s_bad`
     and `readTarget s_bad = t`, yet when `ownerStart v r a p t` wins (`Typed`),
     `PairedStop` requires `Typed` on `s_bad`'s owner callback, which is false!
   * **Fix (reuse `choice_pair` directly):** Do not route through `all_choices` /
     `compared_visit`. Instead instantiate `choice_pair` directly with strengthened
     `Ready` predicates `After2`, `After1`, `After0` (§5.1 below) that conjoin
     `After h old decoded p n k l` with `HasCounts` and the accumulated packer-buffer
     witnesses (`AttachedEntry`, `PathWire.Prior`, `HeadTrail`, `HeadTrail.Inputs`,
     `SameSalt`). This simultaneously gives the exact premises needed by
     `paid_search` and `Records.paired_selected` at `Ring`, **and** supplies
     `HasCounts (runPrefix h w f).1` (§6) from the exact same chain.

---

## 2. Complete inventory of locations read by `(program v)` vs fixed by `Request`

Let `r := saltAt entry h i`, `a := answer entry h i`, and `p = (p_0, p_1, p_2, p_3) : Place`
with `p_0 = p.1` (`< 512`), `p_1 = p.2.1` (`< 992`), `p_2 = p.2.2.1` (`< 512`),
`p_3 = p.2.2.2` (`< 412`), and packed position
`pos(p) = p_0 + 2^9 p_1 + 2^19 p_2 + 2^28 p_3`.

In `src/SignLogSegments2752.lean:62–131`:
* `(program v).ht2 p_3` runs `fromLeaf (fun c => run v .ht2 0 (0, 0, c, p_3)) 0 .ht2`,
  evaluating `base = (0, 0, 0, p_3)` and `chosen = (0, 0, p_2, p_3)` from
  `start v q 0 .ht2 = decode (pay v 0 (BitVec.ofNat 256 0) q)` (`pc = 0x1b48`).
* `(program v).ht1 (p_2, p_3) t_2` evaluates `base = (0, 0, p_2, p_3)` and
  `chosen = (0, p_1, p_2, p_3)` from
  `start v q t_2 .ht1 = install (decode (pay v 0 0 q)) t_2 (cursor q .ht1) (afterReveal .ht2)` (`pc = 0x1e8c`).
* `(program v).ht0 (p_1, p_2, p_3) t_1` evaluates `base = (0, p_1, p_2, p_3)` and
  `chosen = p` from
  `start v q t_1 .ht0 = install (decode (pay v 0 (BitVec.ofNat 256 q.1.val) q)) t_1 (cursor q .ht0) (afterReveal .ht1)` (`pc = 0x209c`).
* `(program v).owner r a p t_0` runs from
  `ownerStart v r a p t_0 = install (decode (pay v r a p)) t_0 (cursor p .ht0 + depth p .ht0) (afterReveal .ht0)` (`pc = 0x20ac`).

The table below lists **every** register and memory location read by any of the four
stage runs (after `pay`/`decode`/`install`), which predicate fixes it on the physical
state `s` (`w` at `.ht2`, `s` at `.ht1`/`.ht0`/`Ring`), and how equality with the
normalized model state is established:

| Address / Register | Contents & Stage Readers | Physical State `s` (`Request` / `Ring` + `ScanAt`) | Model State (`start v` / `ownerStart v`) | Agreement Mechanism |
|---|---|---|---|---|
| `pc` | `0x1c78` (`.ht2`), `0x1e9c` (`.ht1`), `0x20a8` (`.ht0`), `0x69cc` (`Ring`) | `Request.pc : s.pc = treePC l`; `Ring.pc : s.pc = 0x69cc` | `.ht2`: `ht3_run` (`0x1b48 → 0x1c78`); `.ht1/.ht0`: `reveal_call` (`4` steps → `treePC l`); `owner`: `owner_jump` (`1` step `0x20ac → 0x69cc`) | Prefix alignment before `treePC l` / `0x69cc` (§3.1, §5.2) |
| `x2` (stack/frame ptr) | `0x18d0` throughout all stages | `Saved.base : s.getReg .x2 = 0x18d0` | `pay` sets `x2 = 0x18d0`; preserved by `decode`, `ht3_run`, `install`, `reveal_call` | Exact equality `= 0x18d0` |
| `x1` (return link) | `resultPC l` (`0x1c88`, `0x1e10`, `0x1f74`) at `treePC l` | `Request.link : s.getReg .x1 = resultPC l` | Set by `ht3_run` (`.ht2`) and `reveal_call` (`.ht1/.ht0`) | Exact equality `= resultPC l` (`LowerLeaf` is `x1`-parametric via `relink`, `SignLogLeafBuild2752`) |
| `x11` (tree index) | `mem[4320] >>> shift l` (`28, 19, 9`) read at `treePC l` (`4`-step prologue writes `mem[0x2008] := x11` for `LowerLeaf`) | `Request.treeIndex : x11 = s.getMem 4320 >>> shift l`, `s.getMem 4320 = packCoords p` (`req.fields` + `req.coords.packed`) | `q ∈ {base, chosen}` shares upper coordinates of `p` above `shift l`, so `packCoords q >>> shift l = packCoords p >>> shift l` | Bitwise shift identity on `packCoords` (§3.1) |
| `[16, 24]` (`16` B) | `128`-bit PRF secret seed `sk.1`; read by `LowerLeaf.All.build` and `RingRows` (`Seeded`) | `req.extra` (`pathSeed`) + `scan.carry.seed` → `= entry.getMem x` | `vStartup.seed` / `vCarry.seed`, untouched by `pay`, `decode`, `ht3_run`, `install`, `reveal_call` | Both equal `(tailEntry sk m).getMem x` (`x ∈ {16, 24}`) |
| `[4104, 4112]` & `[4160..4184]` | Scratch HASH input/reply buffer (`sa`, `a`); read **only** during `decode`, overwritten on every `ECALL` | Consumed during `ScanAt.attached` (`t → decoded`); never read after `0x1b48` | Consumed during `paid_decode` (`pay v ... → decode ...`); never read after `0x1b48` | Captured in decoded fields `[4320..4376]`, `[5120..5168)`, `[0x70000, 0x70008]` |
| `4320` (`8` B) | Packed coordinates `pos(q)`; `4320 >>> (parent l).shift` read by `UpperOffer.words` (`37, 28, 19`); full `4320` read by `RingRows`, `Menu`, `OwnerOffer` (`4320 >>> 9`) | `req.fields 4320` + `req.coords.packed` → `= packCoords p` | At layer `l`, `packCoords q >>> (parent l).shift = packCoords p >>> (parent l).shift` (`(parent l).shift > shift l`); at `owner`, `q = p` so `mem[4320] = packCoords p` | Upper-shift equality at lower trees; full equality at `owner` (`SameInputs.packedPos`) |
| `4328, 4336, 4344, 4352` (`32` B) | Unpacked coordinates `q_0, q_1, q_2, q_3`: `(parent l).offset = 4328 + 8*(parent l).idx` read by `UpperOffer.words` (`4352` at `.ht2`, `4344` at `.ht1`, `4336` at `.ht0`); `Lower.rowSlot` (`4344` at `.ht2`, `4336` at `.ht1`, `4328` at `.ht0`) read **only after `resultPC l`** by `PathWindow`; `4328` read by `OwnerOffer.words` | `req.fields` + `req.coords` (`first`, `column`, `slot`, `row`) | `(parent l).offset` holds `p_3` (`.ht2`), `p_2` (`.ht1`), `p_1` (`.ht0`) for **both** `base` and `chosen`; `Lower.rowSlot` holds `row p l` for **`chosen`** (and `0` for `base`); `4328` holds `p_0` at `owner` | Up to `resultPC l`, `Lower.rowSlot` is unread so `s`, `base`, `chosen` match; after `resultPC l`, `chosen` matches `s` (`Saved.row_index`) |
| `4360, 4368, 4376` (`24` B) | Ring sign-bit word `4360`, owner row index `4368`, owner height `4376` (`∈ {4, 5, 6}`); read **only** by `RingRows` / `Menu` / `Owner` (unread by lower trees) | `ring.fields` (`= decoded.getMem x`), `ring.height` | `ownerStart v r a p t` decodes the **same** digest `a` and place `p` (`paid_inputs_guard`, `SignLogRingCompared2752.lean:21`) | `SameInputs` (`packedPos`, `bitsWord`, `row`, `height`) |
| `[5008..5032]` (`32` B) | HT3 left/right root quotients; read **only** during `ht3_run` (`0x1b48 → 0x1c78`) to write triple `139` (`0x70d08, 0x70d10`) | `scan.carry.stored` (via Fix 2, §1.2) bounds triple `139` at `ht3_run` (`t → w`); unread after `0x1c78` | `vCarry.stored` supplies `ht3_run` on `start v q 0 .ht2`, writing triple `139` (unread by `.ht2` tree body) | Only bound `< 2^62 * 190214365` needed on physical side (`HeadTrail.Inputs.top`); model `.ht2` never packs |
| `[5120, 5168)` (`48` B) | `46` decoded message-digest ring digits + byte `5166` guard (`digitAt 0..46`) and `Degrees` word `5120`; read **only** by `RingRows` / `Menu` | `ring.fields` (`= decoded.getMem x`), `ring.parameters.digits` | `ownerStart v r a p t` decodes the same `a` with same `.rodata` `FieldConstants` (`RingDigits.matching`) | `SameInputs.digits` + `guard : getByte 5166` (`paid_inputs_guard`) |
| `0x18d0, 0x18d8, 0x1910, 0x1918, 0x1920` | Scan index, paid count, bitmap addresses/mask (`Counter`); read **only** by failure-log retry after a stage miss (never read by stage computations) | `Pending` + `LowerFrame` → `RetryFrame` | Not used by model outcomes (`stop l` / `ownerStop` halt at `missPC l` / `0x8ce8` before retry) | Preserved on physical side by `LowerFrame` (`retry_progress`) |
| `0x18f0` (`8` B) | Incoming `target` (`readTarget`, `< 2^64`) for `UpperOffer` / `OwnerOffer`; overwritten at `PathWindow` exit with outgoing target | `.ht2`: `ht3_run` writes `0x18f0 = 0`; `.ht1/.ht0`/`Ring`: `readTarget s = target` premise | `.ht2`: `ht3_run` writes `0x18f0 = 0`; `.ht1/.ht0`/`owner`: `install` writes `0x18f0 = BitVec.ofNat 64 target` | Exact equality `(getMem 0x18f0).toNat = target` |
| `0x18f8` (`8` B) | Draw-refusal counter `pad` (low 32 bits; `< 14` active, `14` triggers refusal return `x10 = 0`) | `Request.pad : s.getMem 0x18f8 = 0`; at `Ring`, cleared to `0` by `Menu` / `AtSeek` before `OwnerOffer` | `.ht2`: `ht3_run` writes `0x18f8 = 0`; `.ht1/.ht0`: `install` and `reveal_call` write `0x18f8 = 0`; `owner`: `install` and `AtSeek` write `0` | Exact equality `= 0` at search start |
| `0x1900` (`8` B) | Profile number `(profile p).val ∈ {0..3}`; read **only** by `Pack.strip` on winning owner (`0x621c`) | `ring.fields 0x1900` + `ring.coords.number` | `Stores.decoded'` on `pay v r a p` writes `0x1900 = (profile p).val` | Both equal `HT3.word (profile p).val` |
| `0x1908` (`8` B) | Packer path destination pointer `HT3.dst (cursor p l)`; read **only** after `resultPC l` (`PathWindow`) and after winning `OwnerOffer` (`OwnerPath`) | `Request.cursor` / `Ring.cursor` | `.ht2`: `ht3_run` sets `HT3.dst (cursor q .ht2)` (`cursor q .ht2 = cursor p .ht2`); `.ht1/.ht0`/`owner`: `install` sets `HT3.dst (cursor ...)` (`depth chosen .ht1 = depth p .ht1`) | Unread before `resultPC l`; at `chosen` and `owner`, equals `HT3.dst (cursor p l)` |
| `[0x10000, 0x40000)` | DP unranking count tables (`HalfDecode.Cell` width-54, `UpperDecode.Cell` width-43 + narrow HT3 row `160256`); read by `UpperOffer` and `OwnerOffer` callbacks | `HasCounts w` (`allCounts`), preserved across lower trees and handoffs (`handoff_tables`) | `vCarry.counts`, untouched by `pay`, `decode`, `ht3_run`, `install`, `reveal_call` | Both satisfy `allCounts` (defining the unique mathematical count values `cntW`) |
| `[0x50040, 0x56700)` | `822` saved top-tree records (`SavedPath.Data tree`); read **only** by `ht3_run` (`0x1b48 → 0x1c78`) | Used in `ScanAt.launch` (`t → w`) before `0x1c78`; preserved by `req.extra` for retry | `vCarry.path` (`SavedPath.Data tree v`), untouched by `pay` and `decode` | Supplies `ht3_run` on `start v q 0 .ht2` so model reaches `0x1c78` |
| `[0x70000, 0x710e0)` | `180` 24-byte signature packer triples (`4,320` B); written incrementally across decode/HT3/lower reveals/ring/opening; **read only by `Pack.strip` (`0x621c`) after a winning `OwnerOffer`** | Accumulated via `SameSalt` + `HeadTrail` + `Prior` + `PadZero` (§5.1) → valid `Wire.Sig2752 (profile p)` | `vStartup.span` (`[0x70010, 0x710e0) = 0`) → `Buffers` (`SavedSlots` zeros + `Omitted` zeros) + `SaltWords r` → valid normalized `Wire.Sig2752 (profile p)` (`SignLogOwnerSlots2752.md`) | **Not** equated byte-for-byte on earlier tree slots; `Records.paired_selected` proves `Typed t_phys ∧ Typed t_mod` by profile range validity on each side! |
| `[0x2000, 0x6210)`, `[0x44000, 0x50000)`, `[0x80000, 0xff6000)`, `[0x100000, 0x830000)` | Write-before-read workspaces (`LowerLeaf` chains/leaves, `RingRows` columns/labels, `LogHeap` / `Menu` Wagner frames & bucket chains, HT0 mark bank `0x800000`) | Freshly initialized before read in each stage (`LowerLeaf.All.build`, `LogHeap.First`, `RingRows.Twin.clear`, `LogMenu.clear`, `Owner.Heap`) | Freshly initialized by the identical deterministic code from matching inputs | Lockstep write-before-read invariants (`Built`, `LogHeap.First`, `ComparedSearch`, `PairedInventory`) |
| `[0xff6000, 0x1000000)` | `40,960`-byte `.rodata` (`PathData.Table` `[0xffb300, 0xffb3d0)`, `FieldConstants` `0xffc000..`, `Stores.Menu.Table`, `RingRows.Caps`, `OfferZero.Table`, `Coordinates.Limits`) | `req.keep` (`RetryWord` `≥ 0xff6000`) + `scan.carry.high` → `= entry.getMem x` | `vCarry.high` / `vStartup.high`, untouched by `pay`, `decode`, `ht3_run`, `install`, `reveal_call` | Exact equality `= (tailEntry sk m).getMem x` for all `x ≥ 0xff6000` |

---

## 3. Core frame & lockstep lemma: parametric per-layer `Reports` (`ht2`, `ht1`, `ht0`)

Taking item (b) first, we prove `Reports h v s l target p base chosen (reportSteps l)`
uniformly in `l : Layer` (`reportSteps .ht2 = 721000000`, `reportSteps .ht1 = 698000000`,
`reportSteps .ht0 = 674000000`), where:
* `(base, chosen) = ((0,0,0,p_3), (0,0,p_2,p_3))` at `l = .ht2` (`target = 0`),
* `(base, chosen) = ((0,0,p_2,p_3), (0,p_1,p_2,p_3))` at `l = .ht1`,
* `(base, chosen) = ((0,p_1,p_2,p_3), p)` at `l = .ht0`.

### 3.1 Model prefix from `start v q target l` to `treePC l`

For any `q : Place` satisfying `Shares (layerRank l) p q` (i.e. `q.2.2.2 = p_3` at `.ht2`,
`q.2.2 = (p_2, p_3)` at `.ht1`, `q.2 = (p_1, p_2, p_3)` at `.ht0`), define the model's
normalized `Request` state `u_q` reached from `start v q target l` with **zero** oracle
queries:

* **Case `l = .ht2` (`target = 0`):**
  `start v q 0 .ht2 = decode (pay v 0 0 q)` has `pc = 0x1b48` and `x2 = 0x18d0`
  (`paid_decode`, `src/SignLogSegments2752.lean:45`).
  Because `pay` writes only `[4104, 4112]` and `[4160..4184]` and `decode` writes only
  `[4320..4376]`, `[5120..5168)`, `[0x18d0..0x1920]`, `[0x70000, 0x70008]`, `start v q 0 .ht2`
  retains `vCarry.path` (`SavedPath.Data tree`), `vCarry.high` (`≥ 0xff6000`),
  `vCarry.seed` (`{16, 24}`), and `vCarry.counts` (`[0x10000, 0x40000)`).
  Applying `ht3_run` (`src/SignLogHT3Launch2752.lean` / `src/SignLogIndexedLaunch2752.lean:103`)
  from `start v q 0 .ht2` produces `u_q` in `j_0 ≤ 5523` ordinary steps (**0** hash calls),
  with `Prefix image h (stop .ht2) (start v q 0 .ht2) u_q j_0`,
  `TracePrefix h (stop .ht2) (start v q 0 .ht2) u_q j_0 []` (every PC of `ht3_run` lies
  in the HT3 walk window, disjoint from `stop .ht2 = {0x1e8c, 0x142c, 0x136c}`),
  `HT3.Output q.2.2.2.val (start v q 0 .ht2) u_q`, `u_q.pc = treePC .ht2`,
  `u_q.getReg .x1 = resultPC .ht2`, `u_q.getReg .x2 = 0x18d0`,
  `u_q.getReg .x11 = BitVec.ofNat 64 p_3.val`, `u_q.getMem 0x18f0 = 0`,
  `u_q.getMem 0x18f8 = 0`, `u_q.getMem 0x1908 = HT3.dst (cursor p .ht2)` (since
  `q.2.2.2 = p_3`), `PathData.Table u_q`, and `allCounts (Bitmap.mem u_q)`.
* **Cases `l = .ht1` and `l = .ht0` (`target < 2^64`):**
  `start v q target l` has `pc = revealEntry l` (`afterReveal .ht2` or `afterReveal .ht1`),
  `x2 = 0x18d0`, `mem[0x18f0] = BitVec.ofNat 64 target`, `mem[0x18f8] = 0`, and
  `mem[0x1908] = HT3.dst (cursor q l)`.
  Applying `LogCap.reveal_call` (`src/SignLogHeadRequest2752.lean:33`) gives `u_q` in
  `j_0 = 4` ordinary steps (**0** hash calls; PCs in `[revealEntry l, revealEntry l + 16)`
  avoid `stop l`), yielding `Prefix image h (stop l) (start v q target l) u_q 4` and
  `TracePrefix h (stop l) (start v q target l) u_q 4 []`, with `u_q.pc = treePC l`,
  `u_q.getReg .x1 = resultPC l`, `u_q.getReg .x2 = 0x18d0`,
  `u_q.getReg .x11 = u_q.getMem 4320 >>> shift l`, `u_q.getMem 0x18f0 = BitVec.ofNat 64 target`,
  `u_q.getMem 0x18f8 = 0`, `u_q.getMem 0x1908 = HT3.dst (cursor q l)`,
  `PathData.Table u_q`, and `allCounts (Bitmap.mem u_q)`.
  Note: at `q = chosen`, `q.2.1 = p_1` (for `.ht0`) and `q.2.2 = (p_2, p_3)` (for `.ht1, .ht0`),
  so `cursor chosen l = cursor p l` (whereas for `q = base` at `.ht0`, `q.2.1 = 0` may give
  `depth base .ht1 ≠ depth p .ht1`, which is harmless because `base` only needs *some*
  valid `cursor base .ht0` with `cursor base .ht0 + depth base .ht0 ≤ 32`, proved by
  `Attached.Route.room base .ht0`, `src/SignMenuRouteFrame.lean:105`!).

### 3.2 Minimal read-projection `TreeInputs l` and lockstep theorem (`treePC l → resultPC l`)

Define the exact input projection read between `treePC l` and `resultPC l`:

```lean
structure TreeInputs (entry : MachineState) (l : Layer) (p : Place) (target : ℕ)
    (s : MachineState) : Prop where
  pc : s.pc = treePC l
  base : s.getReg .x2 = 0x18d0
  link : s.getReg .x1 = resultPC l
  treeIndex : s.getReg .x11 = BitVec.ofNat 64 (packPos p >>> shift l)
  seed16 : s.getMem 16 = entry.getMem 16
  seed24 : s.getMem 24 = entry.getMem 24
  offerDigit : s.getMem (LowerCall.parent l).offset =
    BitVec.ofNat 64 (LogRows.digit p ⟨(LowerCall.parent l).idx, by cases l <;> decide⟩)
  offerUpper : s.getMem 4320 >>> (LowerCall.parent l).shift =
    BitVec.ofNat 64 (LogRows.upperDigits p ⟨(LowerCall.parent l).idx, by cases l <;> decide⟩)
  targetWord : (s.getMem 0x18f0).toNat = target
  padZero : s.getMem 0x18f8 = 0
  high : ∀ x : Word, 0xff6000 ≤ x.toNat → s.getMem x = entry.getMem x
  counts : allCounts (Bitmap.mem s)
```

**Verification of `TreeInputs (tailEntry sk m) l p target` on all three states (`s`, `u_base`, `u_chosen`):**
* On physical `s` (from `Request retryExtra old decoded p n k l s`, `readTarget s = target`,
  `HasCounts s`, and `ScanAt (tailEntry sk m) tree h mark fs i j old`):
  `pc, base, link, padZero` are fields of `Request`; `targetWord` is `readTarget s = target`
  (at `.ht2`, `out.target` gives `w.getMem 0x18f0 = 0`, so `readTarget w = 0`);
  `seed16, seed24` follow from `req.extra` + `scan.carry.seed`; `high` from `req.keep` +
  `scan.carry.high`; `counts` is `HasCounts s`; and `treeIndex, offerDigit, offerUpper`
  follow from `req.fields` (`4320, 4336, 4344, 4352 ∈ Fields`) + `req.coords` (`Stores.Decoded`).
* On `u_base` and `u_chosen`: every field holds by §3.1, `vCarry.seed`, `vCarry.high`,
  `vCarry.counts`, and `Stores.decoded'` on `pay v 0 _ q`, because `q ∈ {base, chosen}`
  agrees with `p` on coordinate `(parent l).idx` (`3` for `.ht2`, `2` for `.ht1`, `1` for `.ht0`)
  and on all bits `≥ shift l` (and `≥ (parent l).shift > shift l`)!

**Theorem 3.1 (Lower-tree lockstep & `SearchAfter`):**
1. *Single-state execution (`SearchAfter h p l s`):* From any `s` satisfying
   `Request LogCap.extra old decoded p n k l s` and `allCounts (Bitmap.mem s)`,
   `builder_span` (`src/SignLogOfferBuilder2752.lean:38`) reaches `v_leaf` (`Leaf.Built l h u v_leaf`
   with `mem[0x2008] = s.getReg .x11`) in `4 + j_leaf` steps (`j_leaf ≤ leafSteps l`),
   and `begin_search` (`src/SignLogOfferStart2752.lean:64`) initializes `LogHeap.First l v_leaf w_0`
   (`64` cleared `LogHeads` buckets at `heads l 2, heads l 3`, `slots w_0 = credit l`, `pad w_0 = 0`).
   Transporting the existing Wagner batch schedule (`SignRouteBatchLoop.pending_search`,
   `SignRouteParentSearch`, `SignRouteBatchBridge.finishing_search`) across the installed
   `LogHeads.scan_root` / `LogHeads.append_child` call sites (`src/SignLogHeadCalls2752.lean:51–67`,
   whose bucket capacity `256` exceeds every lower-tree frame cap, or exits cleanly via
   `fullPC → missPC` on overflow) yields `Offers.SearchAfter h p l s`
   (`src/SignLogOfferReveal2752.lean:19`), hence by `Offers.request_steps`
   (`src/SignLogIndexedRequest2752.lean:44`):
   * `t` with `Report LogCap.extra p l s t`, `Preserved s t`, `allCounts (Bitmap.mem t)`,
   * `i ≤ 4 + leafSteps l + (Offers.blocks l + Offers.ordinary l)`, and `qs : List Query`
     with `Prefix image h (stop l) s t i` and `TracePrefix h (stop l) s t i qs`.
2. *Two-state lockstep (`TreeInputs` invariance from `treePC l` to `resultPC l`):*
   Given any two states `s_1, s_2` both satisfying `TreeInputs entry l p target s_m`,
   their executions from `treePC l` to `resultPC l` are lockstep-identical:
   * *`4`-step prologue (`treePC l → LowerLeaf.base l`):* reads only `pc, x1, x2, x11`,
     writing `mem[0xb2000] := x1` and `mem[0x2008] := x11`; endpoints agree on `pc`,
     `x2`, `mem[0xb2000]`, `mem[0x2008]`, `[16, 24]`, and `≥ 0xff6000`.
   * *`LowerLeaf.All.build` (`src/SignLogLeafBuild2752.lean:124`):* depends **only** on
     `s.getMem 24 ++ s.getMem 16` (PRF seed) and `mem[0x2008]` (`tree = x11`, see
     `Group` / `Batch` in `src/LowerLeafGroup.lean:24`), plus `.rodata` tables `≥ 0xff6000`.
     By deterministic induction on `LowerLeaf.Exact`, `s_1` and `s_2` issue the exact same
     `blocks l` queries `qs_leaf`, take the exact same step count `4 + j_leaf`, and write
     identical leaf buffers `Stored l g` (`[0xc0000, 0xff6000)` / `[0x2000, 0x6210)`).
   * *`begin_search` (`ports_prefix` + `setup_prefix`, `src/SignLogOfferStart2752.lean:64`):*
     initializes identical frame descriptors (`START`, `END`, `headPtr`, `cursor = 0`) and
     clears `heads l 2, heads l 3` to `0` in `[0x80000, 0xb2018)`, taking identical steps
     with `[]` queries.
   * *Wagner heap build & `UpperOffer` loop (`Offers.loop_steps`, `src/SignLogIndexedOffers2752.lean:65`):*
     internal Wagner joins read only the leaf buffers, `mem[0x2008]`, and the initialized
     heap `[0x80000, 0xff6000)`; each `UpperOffer` (`src/SignUpperOfferHash.lean:40–51`)
     packs `UpperOffer.words (parent l)` from `mem[(parent l).offset]`,
     `mem[4320] >>> (parent l).shift`, and the root pair labels at `x17, x18` (inside the
     identical Wagner heap!), then unranks and screens the hash reply using only
     `mem[0x18f0]` (`target`), `mem[0x18f8]` (`pad`), `allCounts` (`[0x10000, 0x40000)`),
     and `.rodata` (`≥ 0xff6000`).
   * *Conclusion at `resultPC l`:* `s_1` and `s_2` reach `t_1, t_2` at `resultPC l` in the
     **exact same** step count `i` with the **exact same** query trace `qs`, and satisfy:
     `t_1.getReg .x10 = t_2.getReg .x10`, `t_1.getReg .x17 = t_2.getReg .x17`,
     `t_1.getReg .x18 = t_2.getReg .x18`, equal decoded digits `Reveal.digit t_1 m = Reveal.digit t_2 m`,
     and equal Wagner heap cells `∀ a, Lower.Cell a → (t_1.getMem (a + off) = t_2.getMem (a + off))`
     for `off ∈ {0, 8, 16}` (in particular `SameCells l p t_2 t_1 d` for any `Picked` trail `d`).

### 3.3 Closing `Reports h v s l target p base chosen (reportSteps l)`

Apply `counted_reports` (`src/SignLogIndexedReports2752.lean:44`) to `s` using
Theorem 3.1(1) (`Offers.SearchAfter h p l s`). To discharge `MatchReport h v t l target p base chosen`
from `Report retryExtra p l s t`, `Prefix image h (stop l) s t i`, and
`TracePrefix h (stop l) s t i qs` (or directly via `reports_of_matched`,
`src/SignLogMatchedReturns2752.lean:19`), apply Theorem 3.1(2) twice — once to `(s, u_base)`
giving `t_base` and once to `(s, u_chosen)` giving `t_chosen`, both with step count `i`
and trace `qs`:

1. **Prepending the §3.1 quiet prefix (`j_0 ≤ 5523` for `.ht2`, `j_0 = 4` for `.ht1, .ht0`):**
   `start v base target l` reaches `t_base` in `j_0 + i` steps with `TracePrefix ... qs`,
   and `start v chosen target l` reaches `t_chosen` in `j_0 + i` steps with `TracePrefix ... qs`.
   Since `i ≤ reportSteps l < 721,000,000` and `j_0 + i + allowance p l ≪ CYCLE_LIMIT = 2^36`,
   all fuel bounds hold with `> 6.7 × 10^{10}` margin.
2. **Branch `t.getReg .x10 ≠ 1`:** By `rep.tag` (and `pad < 14` invariance; status `4` never
   escapes `Offers`, which converts the 14th draw refusal into `x10 = 0` at `resultPC l`),
   `t.getReg .x10 = 0`, so `t_base.getReg .x10 = 0`. By `base_zero`
   (`src/SignLogReturnReports2752.lean:80`), `(evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l`,
   discharging `casesAtReturn`'s left disjunct!
3. **Branch `t.getReg .x10 = 1`:** Then `t_base.getReg .x10 = 1` and `t_chosen.getReg .x10 = 1`.
   By `Picked.inputs` (`src/SignMenuRouteFrame.lean:121`), `t_base` satisfies
   `Selected h v l target base base t_base a_base qs` and `t_chosen` satisfies
   `Selected h v l target chosen p t_chosen d_chosen qs` (because `row chosen l = row p l`
   and `cursor chosen l = cursor p l`!).
   * Query inclusion: `qs_chosen = qs = qs_base`, so `∀ q ∈ qs, q ∈ qs` is `fun _ hq => hq`!
   * Target agreement: Theorem 3.1(2) gives `SameCells l p t_chosen t d_chosen`, so
     `reports_of_matched` (`same_target` + `Selected.cells`) proves
     `readTarget u = readTarget (evalWithAnswerFn h (run v l target chosen)).1`!

---

## 4. Query-trace classification: `Reached h T p`

Let `T := (program v).S r a`. By `Reached` (`src/SignLogTargetMatch2752.lean:64`), we must
prove `Clean h (addr k p)` (`∀ q ∈ calls h _, unpackWord q.2 0 ≠ 3 ∧ ∀ b, row2752 q = some b → b = addr k p`)
for each stage reached by `T` on `h`:

### 4.1 Lower trees (`k = 3, 2, 1`, i.e. `T.top`, `T.middle`, `T.bottom`)

For layer `l ∈ {.ht2, .ht1, .ht0}` (`k = 3, 2, 1`), `clean_tree`
(`src/SignLogPathCalls2752.lean:33`) rewrites `Clean h (addr k p) (T.s_k p ...)` via
`leaf_calls` and `record_calls` to:
`∀ q ∈ queryTrace h (run v l target base), permitted (addr k p) q`.

Whether `t_base.getReg .x10 = 1` (where `PathWindow.after_dispatch` reaches `successPC l` in
ordinary query-free steps, `through_result` in `src/SignLogPathCalls2752.lean:25`) or
`t_base.getReg .x10 = 0` (where `(lowerRow l).stopped_zero` reaches `missPC l` in `4`
ordinary query-free steps), `TracePrefix.finish` (`src/SignLogHeadTrace2752.lean:160`)
equates `queryTrace h (run v l target base)` with the exact trace `qs = qs_leaf ++ qs_search`
of `u_base → t_base`! Every query `q ∈ qs` comes from one of four `ECALL` families:

1. **Lower-leaf PRF queries (`LowerLeafGroup.prepare_exact`, `wirePrf b l_idx w g_i c_i sk`):**
   `q = mkQuery 1 _ _`, `(w 0).toNat % 256 = TAG_PRF = 1 ≠ 3`, so `classifyQuery q = .prf`,
   `inG (.prf) = True`, and `MaskClasses.hG` gives `row2752 q = none` (exact analogue of
   `common_prf`, `src/SignLogStartupClass2752.lean:50`, with layer `l_idx ∈ {0, 1, 2}`).
2. **Lower-leaf WOTS+ chain queries (`LowerLeafBatch`, `wireCircuit 1 _ 0 l_idx ...`):**
   `classifyQuery q = .wotsChain ...`, `inG (.wotsChain ...) = True`, `unpackWord q.2 0 ≠ 3`,
   and `hG` gives `row2752 q = none` (analogue of `common_step`).
3. **Lower-leaf tip and internal Wagner/Merkle join queries (`htLeafFirst`, `htLeafAgain`, `htMerkle` at layer `l_idx = k - 1 ∈ {2, 1, 0}`):**
   Word `0` has low byte `TAG_CIRCUIT = 0 ≠ 3`, kind `∈ {1, 9, 2}`, layer `l_idx = k - 1`,
   and word `1` (or tree field) equals `u_base.getMem 0x2008 = u_base.getReg .x11 = packPos p >>> shift l`:
   * `k = 3` (`l = .ht2`, `l_idx = 2`): tree index `= p_3.val < 412`, so
     `htOfKind` (`src/Uniform2752MaskLayout.lean:133`) returns `some (.top p_3) = some (addr 3 p)`.
   * `k = 2` (`l = .ht1`, `l_idx = 1`): tree index `= p_2.val + 512 * p_3.val`, so
     `htOfKind` returns `some (.suffix (p_2, p_3)) = some (addr 2 p)`.
   * `k = 1` (`l = .ht0`, `l_idx = 0`): tree index `= p_1.val + 1024 * (p_2.val + 512 * p_3.val)`,
     so `htOfKind` returns `some (.branch (p_1, p_2, p_3)) = some (addr 1 p)`.
4. **Upper judge offer draws (`UpperOffer.query (parent l) u`, `src/SignUpperOfferHash.lean:50`):**
   `q = OfferClass.packet k (LogRows.digit p ⟨k, _⟩) (LogRows.upperDigits p ⟨k, _⟩) payload`
   because `u.getMem (parent l).offset = digit p k` and `u.getMem 4320 >>> (parent l).shift = upperDigits p k`
   (preserved from `u_base` by `Preserved`). By `OfferClass.word0_toNat`, `(unpackWord q.2 0).toNat % 256 = 4`
   (with `1`-block query `≠ 3`), and by `LogRows.decode` + `Header.member`
   (`src/SignLogRowDraw2752.lean:50, 108`), `row2752 q = some (addr k p)`!

### 4.2 Owner (`k = 0`, `T.owner`, when `(T.r3).2.1 = (T.r2).2.1 = (T.r1).2.1 = true`)

For `owner v r a p t_0` (`src/SignLogSegments2752.lean:121`), `calls h (owner v r a p t_0)`
equals `calls h (selfRunUntil image ownerStop CYCLE_LIMIT (ownerStart v r a p t_0))`.
By Step 3 (§5.2 below), `ownerStart v r a p t_0` reaches a terminal `ownerStop` / `Endpoint`
within `< 700,000,000 ≪ CYCLE_LIMIT` steps:
* `owner_jump` (`0x20ac → 0x69cc`): `1` ordinary step, `[]` queries.
* **`RingRows` (`0x69cc → 0x6d8c`, `seed_exact`, `pair_exact`, `link_exact` in `src/SignLogRingCalls2752.lean`):**
  Every query is `mkQuery 1 _ w` with `(w 0).toNat = (pos(p) <<< 8) ||| 231` (since
  `mem[4320] = packCoords p`). Thus `(w 0).toNat % 256 = 231` (`(w 0) ≠ 3`). In
  `PacketClassifier.classifyWords` (`src/Uniform2752PacketClassifier.lean:74–82`), if
  `classifyWords` classifies `q` as `.ringUnary`, `.ringQuarter`, or `.ringHalf`, then
  `ownerPlace q = some ((w 0).toNat / 256) = some (pos(p))` and
  `row2752 q = posAddr (pos(p)) = some (.leaf p) = some (addr 0 p)` (`place_ring`,
  `src/Uniform2752MaskClasses.lean:199`); if `classifyWords` returns `.other`,
  `row2752 q = none`! Either way, `permitted (.leaf p) q` holds!
* **`LogMenu.clear` (`0x6d8c → 0x7164`):** ordinary loop, `[]` queries.
* **Owner menu root & Wagner internal joins (`0x7164 ..`):**
  - *Menu root (`0x6da8`, `.bgsOwnerRoot`):* `1`-block query with `(w 0).toNat % 256 = 0`,
    `(w 0).toNat / 256 % 16 = 5` (so `w 0 ≠ 3`), and `(w 1).toNat % 2^48 = pos(p)`
    (`mem[4320]`); `classifyQuery q = .bgsOwnerRoot _`, `ownerPlace q = some (pos(p))`,
    `row2752 q = posAddr (pos(p)) = some (.leaf p)`.
  - *Owner Wagner Merkle joins (`joinPacket`, `src/Uniform2752MaskClasses.lean:51`):*
    `1`-block query with `(w 0).toNat % 256 = 0`, `(w 0).toNat / 256 % 16 = 6` (`w 0 ≠ 3`),
    and `(w 1).toNat = mem[0x2008].toNat = pos(p)`; `classifyQuery q = .bgsMerkle _ _`,
    `row2752 q = posAddr (pos(p)) = some (.leaf p)`.
* **Owner judge offer draws (`OwnerOffer.query`, `src/SignOwnerOfferHash.lean:35`):**
  `w 0 = (mem[4328] <<< 12) ||| 4` (`mem[4328] = p_0.val`), `w 1 = mem[4320] >>> 9`
  (`= pos(p) / 512`), `w 6 = w 7 = 0`. Thus `q = OfferClass.packet 0 p_0.val (pos(p) / 512) _`,
  `w 0 ≠ 3`, and `LogRows.decode p 0` (`src/SignLogRowDraw2752.lean:108`) gives
  `row2752 q = some (.leaf p)`.
* **Post-offer tail (`Typed` opening + `Pack.strip` → `0x74bc` `ECALL`, or `owner_cut` → `0x8ce8`):**
  All instructions through `0x74b8` or `0x8ce8` are ordinary (`[]` queries). At `0x74bc`,
  `packedState` has `x5 = 1, x10 = 0` (`SYSCALL` halt/output mode, **not** `x5 = 0` hash mode),
  so `selfRunUntil` terminates immediately without issuing a `HashSpec` query!

Hence `Reached h T p` holds unconditionally from `vCarry` and `vStartup`.

---

## 5. Owner comparison (`PairedStop` within `700,000,000` steps) via accumulated `Ready`

### 5.1 Strengthened intermediate `Ready` predicates for `choice_pair`

First recover the deterministic launch decomposition from `AtRequest`'s premises
`scan : ScanAt (tailEntry sk m) tree h mark fs i j old`,
`pay : Paying old t i a p`, `run : Steps SignerLog.image t z c w`, and
`req : Request extra old decoded p n k .ht2 w` (`n = 2^25 - (i+1)`, `k = 26 - (j+1)`):

* **Lemma 5.1 (Unique launch witnesses at `w`):**
  `ScanAt.attached` (`src/SignLogIndexedDecode2752.lean:59`) gives `u_dec` with
  `Steps image t 310 424 u_dec` and `hit : AttachedEntry (tailEntry sk m) h old u_dec n k a p`,
  and `ht3_run` (`src/SignLogIndexedLaunch2752.lean:103`) gives `w'` with
  `Steps image u_dec l_3 c_3 w'`, `out_3 : HT3.Output p_3.val u_dec w'`, and
  `w'.pc = treePC .ht2 = 0x1c78`. Because `t → u_dec → w'` is purely ordinary steps
  (`unique_end`, `src/SignLogMenuClear2752.lean:19`) and `0x1c78` lies outside the
  decoder (`0x13c0..0x1b48`) and HT3 interior (`0x1b48..0x1c74`), `Steps image t z c w`
  with `w.pc = 0x1c78` (`req.pc`) forces **`w = w'`**, so we have `u_dec`,
  `Steps image t 310 424 u_dec`, `hit : AttachedEntry (tailEntry sk m) h old u_dec n k a p`,
  `out_3 : HT3.Output p_3.val u_dec w`, and `Request extra old u_dec p n k .ht2 w`
  (replacing the schematic `decoded` by the actual `u_dec`!).
  Moreover, by Fix 2 (§1.2), `u_dec` satisfies `HeadTrail.Blank u_dec`, `PathWire.ZeroPads old`,
  and `HeadTrail.other p u_dec < 2^62 * 190214365` (from `scan.carry.stored`).

Now define the three `Ready` relations (`ℕ → MachineState → Prop`) passed to
`choice_pair` (`src/SignLogChoicePair2752.lean:16`) at budgets
`b_3 = 721000000`, `b_2 = 563 + 4 + 698000000`, `b_1 = 342 + 4 + 674000000`,
`b_0 = 358 + 1 + 700000000`:

* **`After2 t_2 s_1` (at HT2 reveal exit `u_2`, stepping `567` steps to `s_1` at `treePC .ht1`):**
  `After h old u_dec p n k .ht2 t_2 u_2` (giving `s_1` with `Request retryExtra old u_dec p n k .ht1 s_1`
  and `readTarget s_1 = t_2`) **plus**:
  `HasCounts u_2`, `HasCounts s_1`, `stage_2 : PathWire.Stage p .two w s_1`,
  `Handed .ht2 stage_2`, `(HT3.nonceValue u_dec p_3.val).toNat < Wire.leafNonceR 3`,
  `HT3.label u_dec p_3.val < 131 * 2^120`, and lower-mark/nonce/label bounds for `stage_2`
  (`Earlier` triples `69..89`, leaf nonce `< Wire.leafNonceR 2`, label `< 131 * 2^119`).
* **`After1 t_1 s_0` (at HT1 reveal exit `u_1`, stepping `346` steps to `s_0` at `treePC .ht0`):**
  extends `After2` with `After h old u_dec p n k .ht1 t_1 u_1`, `HasCounts u_1`, `HasCounts s_0`,
  `stage_1 : PathWire.Stage p .one s_1 s_0`, `Handed .ht1 stage_1`, and `stage_1` bounds
  (triples `90..111`, leaf nonce `< Wire.leafNonceR 1`, label `< 131 * 2^119`).
* **`After0 t_0 u_0` (at HT0 reveal exit `u_0`, stepping `359` steps to `s_ring` at `0x69cc`):**
  extends `After1` with `After h old u_dec p n k .ht0 t_0 u_0`, `HasCounts u_0`, `HasCounts s_ring`,
  `stage_0 : PathWire.Stage p .zero s_0 s_ring`, `Handed .ht0 stage_0`, and `stage_0` bounds
  (triples `112..133`, leaf nonce `< Wire.leafNonceR 0`, label `< 131 * 2^120`).

*Why each lower report produces `After{2,1,0}` with zero extra execution work:*
In `Offers.request_steps`, `Preserved s t` (`Safe`) already implies `PathWire.Span s t`
(`[0x70d80, 0x710e0) ⊂ [0x6210, 0x80000)`), `HeadFrame s t` (`[0x70000, 0x70018) ∪ [0x70480, 0x70d80) ⊂ [0x6210, 0x80000)`),
and `allCounts (Bitmap.mem t)`; and `PathWindow.report_cut` (`src/SignLogPathCut2752.lean`)
produces `Lower.Output` and `Handoff`, which preserves `HasCounts` (`handoff_tables`,
`src/SignLogCapCountRows2752.lean:22`), writes the layer's `Reveal` marks (`< 2^121 * 131`),
leaf nonce (`< Wire.leafNonceR`), carry, and path limbs (`< 2^104 * pathRadix`), and advances
to `s_next`! Thus at `s_ring` (`pc = 0x69cc`), assembling `(out_3, stage_2, stage_1, stage_0)`
immediately gives:
1. `SaltWords r s_ring` (`HeadTrail.salt.read hit` for `0x70000, 0x70008`, and `HeadTrail.blank`
   on `Blank u_dec` for `0x70010 = 0`!),
2. after `Ring.seek_inputs` (`s_ring → u_phys`), `f_seek : SaltRecords p a old u_dec u_phys`
   with `HeadTrail f_seek.prior`, `HeadTrail.Inputs f_seek.prior`, `f_seek.toRecords.Bounded`,
   `HeadTrail.Earlier (profile p) u_phys` (`guard` + ring siblings `4..47` from `RingRows`,
   lower marks `69..133` from `stage_{2,1,0}`), `ZeroPads old`, and `HasCounts u_phys`!

### 5.2 Paired owner execution from `(s_ring, ownerStart v r a p t_0)` to `PairedStop`

Let `z := ownerStart v r a p t_0`. We prove `PairedStop h s_ring z 700000000`
(`src/SignLogOwnerOutcome2752.lean:40`, whence `PairedStop.choice` gives `OwnerChoice`):

1. **Ring & menu clear (`s_ring → u_phys`, `z → z.setPC 0x69cc → u_mod`):**
   Apply **`TargetStages.paid_search`** (`src/SignLogRingPaidSearch2752.lean:28`,
   **already proved at `127e2c0807`**!) to `vStartup`, `scan`, `pay`, `Steps image t 310 424 u_dec`,
   `ring : Ring retryExtra old u_dec p n k s_ring`, `pick` (from `selectPhys_some sel`), and
   `SaltWords r s_ring`. This gives:
   * `Prefix image h ownerStop z (z.setPC 0x69cc) 1` (`owner_jump`), and
   * `run_0 : ComparedSearch h p a r s_ring (z.setPC 0x69cc) u_phys u_mod`
     (`src/SignLogRingTwinSearch2752.lean:25`), giving `Prefix image h ownerStop s_ring u_phys i_0`
     and `Prefix image h ownerStop (z.setPC 0x69cc) u_mod j_0` with
     `i_0, j_0 ≤ RingRows.price d 44 + 32881286 ≤ 807293 + 32881286 = 33688579`,
     `ComparedSearch.initial run_0 : InitialPair (height p) u_phys u_mod`
     (`src/SignLogOwnerSearchPair2752.lean:38`), `OfferBase u_phys u_mod`,
     `Prepared p a r u_mod`, `FixedHead u_phys u_mod`, and `SameLabels d u_phys u_mod`.

2. **Paired owner Wagner/menu traversal and callback loop (`u_phys`, `u_mod`):**
   From `InitialPair (height p) u_phys u_mod`, both states sit at `(height p).seek`, with
   `slots = 1,150,000` (`credit 0`), `pad = 0`, `PairedInventory (height p) (fun _ => 0) u_phys u_mod`,
   matching frame limits/divisors/cursors (`Alike`), cleared `LogHeads` tables `2, 3`,
   `OfferBase`, `Prepared p a r` (on `u_mod`), `SaltRecords` + `HeadTrail` + `Earlier`
   (on `u_phys`), `FixedHead`, and `SameLabels`.
   Induct on the remaining menu/traversal fuel (`(slots, remaining frame work)`):
   * **Between offers (menu root hashes, `both_scans`, `both_appends`):**
     - `Stores.Menu` root generation (`0x6da8`, `Menu.priced`): reads `SameRows`,
       `SameLabels`, `mem[4320]`, `Parameters` (identical on both sides!), producing
       identical `32`-byte root records and `MenuLinks` / `Opening` bounds (`halfMark`,
       `quarterMark`, `nonce < 5`, `choices` in `[0x800000, 0x800000 + 24*1134)`).
     - `both_scans` (`src/SignLogOwnerPairedSites2752.lean:30`) and `both_appends` (`L19`),
       together with `Scanned.frames` (`src/SignLogOwnerScanFrames2752.lean:200`),
       `Buckets.off` (`src/SignLogOwnerScanTables2752.lean:50`), and `scan_suffix`
       (`src/SignLogOwnerScanTail2752.lean:25`), step `u_phys` and `u_mod` in lockstep:
       both see identical bucket chain lengths (`Accept` iff `Accept`, empty iff empty),
       preserve `PairedInventory`, `OwnerInputs` (`Prepared.move`, `Records.move_fixed`,
       `OfferBase.move`, `FixedHead`), `pad`, and `slots`, and either both exit on
       exhaustion to `(height p).miss` (`x10 = 0`, a `RetryCut .owner` of `4` steps to
       `0x8ce8`, giving `PairedStop` via `Or.inr`!) or both arrive at `(caller p).base`
       with `AtPair (caller p)` (`count ≠ 0`, `Pair`, `¬ Veto` matching via `OfferBase.offer`!).
   * **At a paired `OwnerOffer` (`(x_phys, x_mod)` at `(caller p).base` with `pad < 14`, `slots > 0`):**
     By `PairedInventory` (`live.label` and `live.child` on `Occupied` records) + `OfferBase`,
     we have `OwnerCells (profile p) row x_phys x_mod` and `OfferCells x_phys x_mod`, whence
     `OwnerOffer.query x_phys = OwnerOffer.query x_mod` (`offer.query_eq cells`) and
     `status x_phys (h (query x_phys)) = status x_mod (h (query x_mod)) ∈ {0, 1, 4}`!
     Apply `OwnerPass.Ready.total` (`src/SignLogOwnerLocal2752.lean:43`) to both sides
     (`≤ 12,265` steps each):
     - **Case `status = 4` (14th draw refusal):** Both return to `(caller p).link` in
       `≤ 12,257` steps with `x10 = 0` (`RetryCut.zero`, `4` steps to `0x8ce8`, preserving
       `x2 = 0x18d0` and `LowerFrame s_ring`), giving `PairedStop` via **`Or.inr`**!
     - **Case `status ∈ {0, 1}` with `Done` returning `Resume` (`x10 ≠ 1`, i.e. screen miss or `Veto`):**
       Both decrement `slots` by `1` (and increment `pad` equally: `+1` on `status = 0`, `+0` on
       screen/veto miss after draw hit, maintaining `pad x_phys = pad x_mod < 14` since
       `status = 4` caught `pad = 13` draw misses!), preserve `OwnerInputs` (`Context.callback`),
       and re-enter `(height p).seek` for the inductive step!
     - **Case `Done` with `t_phys.getReg .x10 = 1` (winning selection!):**
       By `(offer.selection cells first second).mpr hit`, `t_mod.getReg .x10 = 1` as well!
       On `x_phys`, `OwnerInputs.sources` (`src/SignHeadTransfer.lean:55`) gives
       `SourceBounds` → `ok : Ranges (input row leftPairs x_phys (h (query x_phys)))`;
       `SameLabels` + `SameRows` + `PairedInventory` gives `ReadCells` (`src/SignLogOwnerReadCells2752.lean:17`);
       `FixedHead` gives `fixed`; and `ZeroPads old` gives `pads`.
       Applying **`Attached.Route.Records.paired_selected`** (`src/SignLogOwnerSelectedStop2752.lean:35`,
       **already proved**!) yields **`PairedStop h s_ring z 700000000`** (`Or.inl`, `Typed t_phys ∧ Typed t_mod`)!

3. **Step budget check (`≤ 700,000,000`, detailed in §5.3 below):**
   - Ring + `LogMenu.clear` + initial setup (`TargetStages.paid_search`):
     `≤ 33,688,579` steps on physical (`1 + 33,688,579 = 33,688,580` on model).
   - Leaf `OwnerMenu` calls + Wagner frame scans/appends (all non-offer heap traversal):
     for `caps (height p) = [0, c_1, …, c_h]` (`h ∈ {4, 5, 6}`, `src/SignLogOwnerRows2752.lean:15`),
     write `H_h = 2 c_1 = 24,500`, `C_h = ∑_{l=1}^h 2^l c_l`, `L_h = 2^h c_h`, and
     `P'_h = ∑_{l=2}^h 2^{l-1} c_l^2`. By Lemma 5.2 (§5.3), non-offer menu and Wagner
     traversal takes at most
     `W_step(h) := 1,485 · L_h + 11 · P'_h + 2,568 · H_h + 166 · C_h + 744 ≤ 342,142,288`
     RISC-V steps (attained at `h = 4`; `322,906,992` at `h = 5`; `334,636,672` at `h = 6`),
     and under the coarser cycle-level coefficients of `SignLogOwnerRow2752` (§5.3) at most
     `2,679 · L_h + 11 · P'_h + 2,560 · H_h + 766 · C_h ≤ 388,735,704` steps (`≤ 403,103,464`
     even maximizing `L_h`, `P'_h`, `C_h` independently across `h`).
   - Root nonempty scan + offer callback loop (`slots ≤ 1,150,000`):
     walking from `(height p).seek` (or child `resume`) through `both_scans` (`≤ 14` steps)
     and operand orientation (`≤ 20` steps) to `(caller p).base` takes `≤ 1 + 19 + 14 + 20 = 54 ≤ 59`
     steps, and each non-draw callback (`OwnerPass.Ready.total`, `src/SignLogOwnerBody2752.lean:51`)
     takes `39 + 1 + 73 + 15 = 128` steps (`59 + 128 = 187 ≤ 207` steps per non-draw offer),
     while the at most `14` draw hits (`13` screen/veto refusals + `1` winning selection or
     `14`th-draw `status = 4` cut) add `≤ 14 × 12,265 = 171,710` callback steps
     (`59 + 12,265 < 207 + 12,265`), totaling at most
     `207 × 1,150,000 + 171,710 = 238,221,710` steps.
   - Post-selection `Typed` opening + `Pack.strip` + `TailCode`: `84,845` steps
     (`≤ 84,945` cycles, `src/SignLogOwnerCycles2752.lean:50`; or `4` steps on `RetryCut`).
   - **Total owner steps:**
     `33,688,580 + 342,142,288 + 238,221,710 + 84,845 = 614,137,423 ≤ 700,000,000`
     (`85,862,577` steps of slack; or `≤ 675,098,599 ≤ 700,000,000` under the componentwise-maximized
     cycle coefficients, and `≤ 691,012,668 ≤ 700,000,000` directly from `SignLogOwnerRow2752.owner_row`,
     see §5.3).

### 5.3 Addendum: Closed-form Wagner/menu bound over `caps h` and `owner_row` comparison

*(Clarification replacing the earlier `< 25,000,000` placeholder and `688,266,438` citation in §5.2 step 3.)*
In `src/SignLogCapCountRows2752.lean:98` and `src/SignLogOwnerRow2752.lean:33`, `688,266,438`
is **not** a menu-only bound: it is the **whole-owner** residual ordinary-cycle allowance
(`45,051,910` ring `+ 13,504 × 2,630` menu `+ searchOrdinary` [`603,699,008`, including
`206 × 1,150,000` offer ordinary cycles] `+ 4,000,000` exit = `688,266,438`), paired with
`2,746,229` hash blocks (`807,293` ring `+ 13,504 × 49` menu `+ 2 × 63,620 + 1,150,000` search).
Adding `688,266,438` on top of separate ring and offer terms double-counts both and exceeds
`700,000,000`, whereas `< 25,000,000` omits the deeper level-`2..h` quadratic scans (`11 P'_h`).
Both routes below give exact bounds strictly inside `700,000,000`:

1. **Lemma 5.2 (Closed-form RISC-V step bound over `caps h`):**
   For `h = height p ∈ {.four, .five, .six}`, `caps h = [0, c_1, …, c_h]`
   (`src/SignLogOwnerRows2752.lean:15`) installs capacities:

   | `h` | `[c_1, …, c_h]` | `H_h = 2 c_1` | `C_h = ∑_{l=1}^h 2^l c_l` | `L_h = 2^h c_h` | `P'_h = ∑_{l=2}^h 2^{l-1} c_l^2` | `W_step(h)` |
   | --- | --- | ---: | ---: | ---: | ---: | ---: |
   | `4` | `[12250, 2640, 1250, 616]` | `24,500` | `54,916` | `9,856` | `23,224,848` | `342,142,288` |
   | `5` | `[12250, 2640, 1250, 162, 274]` | `24,500` | `56,420` | `8,768` | `21,600,368` | `322,906,992` |
   | `6` | `[12250, 2640, 1250, 162, 77, 211]` | `24,500` | `63,620` | `13,504` | `21,918,688` | `334,636,672` |

   Every non-offer instruction between `(height p).seek` and `PairedStop` partitions into four
   disjoint closed-form charges:
   * **Leaf `OwnerMenu` calls (`≤ 1,485 · L_h` steps, excluding the `7 n` leaf twin loop charged in `P'_h`):**
     `Active.tip` enters `OwnerMenu.run` (`src/OwnerMenu2752.lean:128`) only when `END < LIMIT`,
     and `OwnerTip.finish` advances `END` by `32`, so at most `L_h` calls occur. Each call runs
     `OwnerTip.prepare` (`7` steps), `Menu.call_walk` (`src/SignMenuRun2752.lean:288`:
     `7` entry `+ 2 × (11 + 693 + 5)` cold-half walks `+ 23` `root_packet_walk` `+ 1` `ECALL`
     `+ 20` `answer_walk` `≤ 1,469` steps, since each `MenuMiss.fill` [`src/SignMenuMiss2752.lean:662`]
     uses `75` glue steps `+ 3` `MenuChain` runs of degree `d ≤ 7` at `7 + 27·7 + 3 + 8 = 207`
     steps each [`src/MenuChainRun2752.lean:199`]), and `OwnerTip.finish` fixed steps
     (`3` `init` `+ 2` `search_bound` base `+ 3` `exitCost` `= 8 ≤ 9` steps,
     `src/OwnerTip2752.lean:123`), totaling `7 + 1,469 + 9 = 1,485` steps per leaf
     (and `≤ 49 + 2,630 = 2,679` cycles/steps in `SignLogOwnerRow2752.menus`).
   * **Deeper partner and twin loops at levels `l = 2..h` (`≤ 11 · P'_h` steps):**
     - *Partner scans at inner parent `j` of level-`l` siblings (`2^{l-1}` parents, draws `0 ≤ n < 2 c_l`):*
       By `Lazy.Result.cost` (`src/SignOwnerLazyWalk.lean:133`), each scan chunk from cursor `k`
       to `k'` costs `≤ 4 (k' - k)` loop steps (plus `+9` on a hit or `+5` on empty advance,
       charged linearly in `C_h`), telescoping over draw `n` to `4 · count n = 4 ⌈n/2⌉` steps;
       summing over `0 ≤ n < 2 c_l` gives `∑_{n=0}^{2 c_l - 1} 4 ⌈n/2⌉ = 4 c_l^2` per sibling pair,
       hence `4 P'_h` steps.
     - *Twin scans at level-`l` frames (`l ∈ 2..h`):*
       Neither `OwnerMatched.Inserted` (`l < h`, `cost ≤ 7 n + 65`, `src/SignOwnerHeapInsert.lean:105`)
       nor `OwnerTip.finish` (`l = h`, `cost ≤ 7 n + 9`, `src/OwnerTip2752.lean:123`) aborts on a
       deeper twin (they set `x26 = 1` and advance `END`), so `n` takes each value `0 ≤ n < c_l`
       at most once per frame; across both siblings, `2 ∑_{n=0}^{c_l - 1} 7 n = 7 c_l (c_l - 1) < 7 c_l^2`,
       giving `< 7 P'_h` steps, and `(4 + 7) P'_h = 11 P'_h` combined.
   * **Root-child indexed bucket appends (`l = 1`, `≤ 2,568 · H_h` steps):**
     `both_appends` (`src/SignLogOwnerPairedSites2752.lean:19`) costs `≤ 2,568` steps per call
     and is entered only when `END < LIMIT` at root child `j ∈ {2, 3}`. Every `Accept` advances
     `END` by `32`, and at most one call takes `¬ Accept → h.miss` (terminating the visit while
     still consuming an unallocated slot `c(2) + c(3) < H_h`). Hence `both_appends` runs at most
     `H_h = 2 c_1 = 24,500` times: `2,568 × 24,500 = 62,916,000` steps.
   * **Linear frame control, descents, inner joins, and empty scans (`≤ 166 · C_h + 744` steps):**
     Each committed nonroot slot (`≤ C_h`) pays at most `18 + 6 = 24` descent/tip-test steps
     (`Active.descend`, `Active.tip`, `src/SignOwnerHeapSeek.lean:44`, `src/SignOwnerHeapMenu.lean:34`),
     at most `34 + 66 = 100` inner-match and `OwnerMatched` hash/commit fixed steps (`l < h`),
     and at most `16 + 14 + 12 = 42` parent-resume and empty-scan advance steps (`24 + 100 + 42 = 166`),
     while the single unfinished root-to-leaf chain (`≤ h ≤ 6` open frames before `Active.full`
     [`4 + 1` steps], `¬ Accept`, `status = 4`, or selection) adds `≤ 6 × 124 = 744` steps.

   Summing gives `W_step(h) ≤ 342,142,288` and total visit steps `≤ 614,137,423 ≤ 700,000,000`.

2. **Direct whole-owner row bound (`SignLogOwnerRow2752.owner_row`):**
   Alternatively, once the four segment hypotheses (`ring`, `menus`, `seek`, `retry`) of
   `owner_row` (`src/SignLogOwnerRow2752.lean:25–33`, `docs/reduction/SignLogOwnerCycles2752.md`,
   `docs/reduction/Uniform2754WorkerThreeLogTermination2752.md` §4) are instantiated, every
   `ECALL` hash block is `1` interpreter step and every ordinary instruction costs `≥ 1` cycle,
   so the entire owner execution from `0x69cc` (`1` step after `owner_jump`) uses at most
   `1 + 2,746,229 + 688,266,438 = 691,012,668 ≤ 700,000,000` steps (`8,987,332` steps of slack).

---

## 6. `HasCounts (runPrefix h w f).1` and total budget closure

### 6.1 `HasCounts` on every failure prefix (item (d))

Recall `HasCounts s := allCounts (Bitmap.mem s)` (`CountCell` in `[0x10000, 0x40000)`,
`src/SignUpperCounts.lean:103`), and `runPrefix h w f` (`src/SignLogRetryChain2752.lean:15`):
`x := treeRun h w .ht2`, `y := treeRun h x.1 .ht1`, `z := treeRun h y.1 .ht0`,
and `Issue.chain h w` for `.owner`.

Suppose `((program v).S r a).outcome h p = .inl f`:

1. **`f = .third` (HT2 fails):**
   `w` satisfies `HasCounts w` (premise of `AtRequest`). By §3.3, `Offers.request_steps`
   reaches `t_2` (`t_2.pc = resultPC .ht2`, `t_2.getReg .x10 = 0`) with `allCounts (Bitmap.mem t_2)`,
   and `(lowerRow .ht2).stopped_zero` steps `t_2 → u_miss` (`u_miss.pc = missPC .ht2 = 0x142c`)
   in `4` register-only instructions (`u_miss.mem = t_2.mem`). Since `Prefix.finish` equates
   `(treeRun h w .ht2).1 = u_miss`, `HasCounts (runPrefix h w .third).1` holds!
2. **`f = .second` (HT2 passes, HT1 fails):**
   HT2 passes, so `(treeRun h w .ht2).1 = u_2` (`u_2.pc = successPC .ht2 = afterReveal .ht2`)
   from `After2`, which already carries `HasCounts u_2` (`handoff_tables` preserves `[0x10000, 0x40000)`
   across `PathWindow.cut`). Then `reveal_call` (`4` steps `u_2 → s_1`, writing only `0x18f8 ∉ [0x10000, 0x40000)`),
   `Offers.request_steps` (`s_1 → t_1`), and `stopped_zero` (`t_1 → u_miss`, `mem` unchanged)
   preserve `allCounts`, giving `HasCounts (runPrefix h w .second).1`!
3. **`f = .first` (HT2 and HT1 pass, HT0 fails):**
   Identical: `After2` and `After1` give `(treeRun h w .ht2).1 = u_2` and
   `(treeRun h u_2 .ht1).1 = u_1` with `HasCounts u_1`, and `reveal_call` + `Offers.request_steps` +
   `stopped_zero` at `.ht0` give `HasCounts (runPrefix h w .first).1`!
4. **`f = .owner` (all three lower trees pass, owner fails):**
   `After0` gives `three_paths` (`src/SignLogChainAgreement2752.lean:33`):
   `(Issue.chain h w).1 = (haltRun h u_0).1` where `u_0` (`pc = 0x20ac`) has `HasCounts u_0`,
   stepping in `1` jump (`owner_jump`, `mem` unchanged) to `s_ring` (`HasCounts s_ring`).
   Along the failing owner prefix `s_ring → u_end` (`u_end.pc = 0x8ce8`, `PairedStop` right
   disjunct), every memory write lies outside `[0x10000, 0x40000)`:
   * `RingRows` (`0x69cc → 0x6d8c`): writes only `[4096, 4192)` (`OffPacket`),
     `[0x18f0..0x2060)`, `[0x2000, 0x6210)`, `[0x44000, 0x50000)`, `[0x70000, 0x70480)`;
   * `LogMenu.clear` (`0x6d8c → 0x7164`): `OutsideMenu` preserves all `< 0x80000`;
   * `Stores.Menu` + `LogHeads` + `OwnerOffer` + `owner_cut`: `OwnerInputs` / `Callback.Away`
     preserves `[0x2060, 0x80000)` (`[0x10000, 0x40000) ⊂ [0x2060, 0x80000)`!), and
     `owner_cut` modifies only `x6, pc` (and on `refused`, register reloads with `mem` unchanged).
   Therefore `allCounts.preserve` gives `HasCounts (runPrefix h w .owner).1`!

### 6.2 Arithmetic budget check (item (e))

With `revealSteps .ht2 + advanceCost .ht2 = 563 + 4 = 567`,
`revealSteps .ht1 + advanceCost .ht1 = 342 + 4 = 346`, and
`revealSteps .ht0 + advanceCost .ht0 = 358 + 1 = 359`:

`721,000,000 + (567 + 698,000,000) + (346 + 674,000,000) + (359 + 700,000,000) + 45 = 2,793,001,317 ≤ 2,794,000,000`
(`998,683` steps margin, already checked by `decide +kernel`), and in `AtRequest.selected`,
`5,833 + 2,794,000,000 + 5 = 2,794,005,838 ≤ 2,839,000,000`.

---

## 7. Lean module and cost plan (for transcription)

To keep peak memory low and single-file elaboration fast (`< 30 s` per file, zero large
`decide`), split transcription across seven small modules on top of `127e2c0807`:

1. **Patch `SignLogCapState2752` / `SignLogCapFrame2752` / `SignLogCapReturn2752` / `SignLogIndexedBoot2752` (~45 lines diff):**
   Add `PadWord` (`52` words) and `RootQuotientWord` (`4` words `5008..5032`) to `SavedWord`,
   `retryExtra` / `LogCap.extra`, and `RetryAddress`; carry `TopTokens.Stored s rootPair`
   (with the two `< 2^62 * 190214365` root quotient bounds) and `PadZero s` in `Carry`,
   forwarding `frame.tokens` and `BootSpan.first` in `BootFrame.front`. Extend `extra_safe`
   (`SignLogOfferSupply2752`) and `extend_retry_frame` (`SignLogRetryHandoff2752`) by two
   `omega`/`decide` lines.
2. **`src/SignLogLowerSearch2752.lean` (~110 lines):**
   Connect `SignRouteBatchLoop.pending_search` / `SignRouteParentSearch` / `finishing_search`
   to `LogHeads.scan_root` / `append_child` (`SignLogHeadCalls2752`) to discharge
   `Offers.SearchAfter h p l s` (Theorem 3.1(1)).
3. **`src/SignLogTreeLockstep2752.lean` (~130 lines):**
   Define `TreeInputs`, prove §3.1 model alignment (`start v q target l → u_q` via `ht3_run`
   and `reveal_call`), prove Theorem 3.1(2) (`TreeInputs` lockstep `treePC l → resultPC l`),
   and conclude `Reports h v s l target p base chosen (reportSteps l)` via `reports_of_matched` (§3.3).
4. **`src/SignLogStageClean2752.lean` (~130 lines):**
   Prove the seven single-site query classification lemmas (§4.1–4.2) using `MaskClasses.hG`,
   `htOfKind`, `LogRows.decode`, and `place_ring` / `posAddr`, and assemble
   `Reached h ((program v).S r a) p` via `clean_tree` and `TracePrefix.finish`.
5. **`src/SignLogOwnerLockstep2752.lean` (~140 lines):**
   Compose `TargetStages.paid_search` (`127e2c0807`) with `both_scans`, `both_appends`,
   `OwnerPass.Ready.total` (`127e2c0807`), `OwnerInputs.sources`, and `Records.paired_selected`
   with the closed-form `caps (height p)` step bound `W_step(h) ≤ 342,142,288` (or `owner_row`
   `691,012,668`, §5.2–5.3) and `207 * slots + 171,710` offer-loop bound to prove
   `PairedStop h s_ring (ownerStart v r a p t_0) 700,000,000` (§5.2).
6. **`src/SignLogFailureCounts2752.lean` (~90 lines):**
   Define `After2`, `After1`, `After0` (§5.1), prove Lemma 5.1 (`unique_end` launch recovery
   at `w`), and prove `HasCounts (runPrefix h w f).1` across all four stages (§6.1).
7. **`src/SignLogAtRequest2752.lean` (~70 lines):**
   Combine `SignLogStageClean2752`, `SignLogTreeLockstep2752`, `SignLogOwnerLockstep2752`,
   `SignLogFailureCounts2752`, and `choice_pair` to prove `AtRequest (tailEntry sk m) tree v h (mark rootPair)`
   and wire `BootProof.paths`'s `paid` premise in `SignLogIndexedBootPaths2752`.
