# Memory Map, Offer Register Plan, and Carry Interface for a 2,752 Signer

**Status: a design proposal, unreviewed, not adopted.** Written by a math worker in answer to the four constraints listed on [SignerImage2752.md](../SignerImage2752.md) ("What the split decoder asks of a signer"). The region table of section 1 is assembled from Lean constants and, where marked, from a decode of unproved code; the author reports a script check that the regions are pairwise disjoint, not repeated by anyone else. The lead recomputed one thing: the alternative encoding of section 3.2 item 3 does fit, 22,015.97888 of 22,016 bits with the stated radices. Nothing here is in Lean, no 2,752 image exists, and section 3.3 lists what the author could not determine, including that the search work window does not fit the candidate's second tree without a per-table boundary.

This note specifies a complete `16 MiB` (`[0x000000, 0x1000000)`) memory map and offer register-save plan for a `2,752`-byte signer that calls the `2,752` RV64 split decoder (`Alias29.U2752.SplitDecoder`, `src/SplitDecoder.lean`) inside joint-search offers (`OneSpecAll`, `src/Uniform2752OfferPieces.lean`).

1. **Section 1** tabulates every memory region used by the `2,754` signer on `main`, with exact addresses, byte sizes, writers, lifetimes, and Lean citations (marking explicitly the items known only from packed-word decoding).
2. **Section 2** gives the proposed `2,752` memory map, listing every relocated constant, the stack bounds, the `22`-word decoder output window, and the `8`-register save area across `SplitDecoder`.
3. **Section 3** quantifies the code-byte and cycle impacts (including a `+2`-cycle overrun against the `48`-cycle missed-offer bound when `DrawArithmetic` replaces `div_run`), analyzes what folding the four layer carries into field `139` changes in the signer and verifier (and exhibits an alternative `2,752`-byte low-bit split that preserves `carry = node mod CT`), and lists what remains undetermined on `main`.

---

## 1. Complete Memory Map of the 2,754 Signer (`[0x000000, 0x1000000)`)

In the zkVM execution model (`ShrincsGolf.Riscv`), `MEMORY_BYTES = 2^24 = 0x1000000` (`16,777,216` B). Program instructions live in `image.code` (`3,322` words = `13,288` B in `Sign.image`, `src/Alias29Images.lean:153`), while `image.data` (`40,960` B in `Sign.image`) is loaded at the top of RAM at `dataBase image = 2^24 - image.data.length = 0xff6000` (`16,736,256`), and `initialState` initializes `x2` (`sp`) to `dataBase image` (`src/Uniform2752TopExit.lean:132-136`). All RAM addresses `[80, dataBase)` start zeroed (`src/SignInitialScratch.lean:6-7`).

Items marked **`[INFERRED]`** come from decoding packed words of unproved routines (`ht_sign`, `pack_sig`) as recorded in `docs/SignerImage2752.md` §7, rather than from a proved Lean statement on `main`.

| Address Range (hex) | Bytes | Region / Name | Who Writes It and When | Who Reads It / Lifetime | Lean Citation |
| :--- | ---: | :--- | :--- | :--- | :--- |
| `[0x000000, 0x000020)` | `32` | Secret key `sk` (`seed` at `0x10..0x20`) | Harness `initialState` before start | Read by top-tree, `Startup`, `hs_pre0`, `ht_sign`; guarded (`< 4096`) all run | `Uniform2752SeedAtStart.lean:51`, `Alias29TreeStatic.lean:34` |
| `[0x000020, 0x000030)` | `16` | Input layout gap (`publicKey = 32` unused in `.sign`) | Untouched (`0`) | Unused in `.sign` | `Alias29Images.lean:221` |
| `[0x000030, 0x000050)` | `32` | Message `msg` (`4` words at `48, 56, 64, 72`) | Harness `initialState` before start | Read by `Hot.stream` on every salt query; guarded (`< 4096`) all run | `Alias29HotRun.lean:39`, `Alias29TreeStatic.lean:20` |
| `[0x000050, 0x000b13)` | `2,755` | Output signature buffer (`layout.signature = 80`) | **`[INFERRED]`** `pack_sig` after winning attempt (`2,754` / `2,755` B) | Read by harness `readOutput` at halt | `Alias29Images.lean:220-221`, `PackedStores2752.lean:28` |
| `[0x001000, 0x001040)` | `64` | `ADDR_HBUF` (1-block hash input buffer) | Top tree, `Startup`, `Hot.boot`, `hs_pre0`, ring, `ms_search` (`Scr`), `ht_leaf` | Transient per `ECALL` (not used by `u_offer`, which hashes from `UB`) | `Alias29TreeHash.lean:14`, `Alias29SrShared.lean:104` |
| `[0x001040, 0x001060)` | `32` | `ADDR_HOUT` (`4160`, 256-bit hash digest output) | Same hash callers as `ADDR_HBUF` | Read immediately after `ECALL` (including digest gate at `4160..4184`) | `Alias29TreeHash.lean:13`, `Alias29TreeDoubleRun.lean:104` |
| `[0x0010a0, 0x0010e0)` | `64` | **`[INFERRED]`** Leaf carry quotients (`0x10a0 + 16 * l`) | **`[INFERRED]`** `hs_pre0` (`l = 0`) & `ht_sign` (`l = 1..3`) via `divmod_128_64` | **`[INFERRED]`** Read by `pack_sig` on winning attempt | `docs/SignerImage2752.md` §7 (no Lean declaration) |
| `[0x0010e0, 0x001120)` | `64` | Accepted digest coordinates (`4320, 4328, 4368, 4376`) | `decode_hmsg_fields` (`Caller.Signed`) upon hot-block hit | Read by `hs_pre0` (`4320, 4328`) and ring `Reached.enter` (`4320, 4368, 4376`) | `Alias29PreInput.lean:62-64`, `Alias29RingInvoke.lean:19-30` |
| `[0x001260, 0x001310)` | `176` | `ADDR_WOTS_DIGS` (`22 × 8` B unpacked WOTS digits) | `unrank_wots` inside `u_word` (`msUF`, `msU`), and leaf routines | Read by `fold_ok`, `ucnt_loop`, `ht_sign` / `pack_sig` | `Alias29TreeLeafBase.lean:14`, `Alias29JointOffer.lean:155` |
| `[0x001360, 0x001378)` | `24` | `ADDR_AUTH0` (`4960`, layer-0 sibling leaf `Node`) | `hs_pre0` (`Pre.work`, `q4_run`) | Preserved across ring/searches for `pack_sig` | `Alias29PreBlocks.lean:18`, `Alias29PreWork.lean:29` |
| `[0x001380, 0x0013b0)` | `48` | Startup salt / top-mark block (`4992..5040`, `x21 = 4992`) | `Startup.twoMarks` (`Startup.setup`) once after top tree | Read by `Startup.salt` and `Hot` across all retry attempts | `Alias29StartReady.lean:21`, `Uniform2752TopExit.lean:31` |
| `[0x001440, 0x0015b0)` | `368` | Ring low scratch (`5184..5552`) | `bgs_sign` / ring (`Alias29.Images.Ring.regions`) | Live only during ring traversal (before `msUF`) | `Alias29RingBoundary.lean:15` |
| `[0x0015d0, 0x001780)` | `432` | WOTS chain/leaf fold buffer (`0x15d0..`, `hs_pre0` `0x1600..0x1780`) | `SG_ht_leaf` / `fold_buf` during top tree, `hs_pre0`, `ht_sign` | Transient inside leaf evaluations (idle during `ms_search`) | `Alias29TreeLeafFrame.lean:215`, `Alias29PreWork.lean:21` |
| `[0x001a00, 0x001a48)` | `72` | `ADDR_SMALL_DIGS` (found tree nonces & `0x1a40` scratch) | Post-search path/nonce extraction (`NonceAt`) | Read by `pack_sig` on winning attempt | `Alias29JointPath.lean:20`, `Alias29JointFound.lean:28` |
| `[0x002000, 0x0025d8)` | `1,496` | Ring capture slots (`8192..8216` `yok`, `8224..9688` `Slot`) | `bgs_sign` / ring (`writeChanges`) | Read after ring / by `pack_sig` | `Alias29RingChanges.lean:16, 37`, `Alias29RingBoundary.lean:15` |
| `[0x003600, 0x0038d0)` | `720` | Leaf chain scratch | `SG_ht_leaf` during top tree, `hs_pre0`, `ht_sign` | Transient inside leaf evaluations (idle during `ms_search`) | `Alias29PreWork.lean:21` |
| `[0x004000, 0x0041a0)` | `416` | `coefs` multi-precision limb scratch (`Lims`, `52` words) | `coefs` / `Alias29TreeDiv` during leaf generation (`top`, `hs_pre0`, `ht_sign`) | Transient inside `coefs` (**completely idle throughout `ms_search`**) | `Alias29TreeDiv.lean:180, 259`, `Alias29PreWork.lean:22` |
| `[0x004900, 0x0049b8)` | `184` | `ADDR_UB` (`UB`, joint-search offer control & hash block) | `hs_pre0` / `ht_sign` (init `UBAt`/`UBFAt`); `u1_offers`/`u_offer`/`u2_root` (`+16..+48, +64..+96, +112..+152`) | Live throughout each `msUF` / `msU` joint search (`+0..+64` hash in, `+64..+96` hash out, `+96` carry, `+104` meta ptr, `+112` `n`, `+120` `j`, `+128` `e`, `+136` `pt`, `+144` hit flag) | `Alias29JointOffer.lean:112-145`, `Alias29JointContract.lean:17-39` |
| `[0x005c00, 0x006000)` | `1,024` | Top-tree group polynomial coefficients (`CoeffSame`, `23552..24576`) | `coefs` during top-tree 12-leaf group build | Live across a 12-leaf group in top-tree build | `Alias29TreeInvariant.lean:14` |
| `[0x006400, 0x006728)` | `808` | Layer-0 group polynomial coefficients (`CoefAt`, `0x6400`) | `coefs_run` in `hs_pre0` (and `ht_sign` leaf groups) | Read by `htLeaf_layout` in `hs_pre0` (idle during `ms_search`) | `Alias29PreWork.lean:22, 31, 69` |
| `[0x010000, 0x028000)` | `98,304` | Odd-layer WOTS DP count table (`dpA 1 = dpA 3`, `w = 43, V = 396`) | `Startup.tables_run` (`build_dp0_only`) once at startup | Read by `unrank_wots` at layers `1, 3`; guarded (`[65536, 393216)`) all run | `Alias29DpMath.lean:56`, `Alias29StartTables.lean:11` |
| `[0x028000, 0x040000)` | `98,304` | Even-layer WOTS DP count table (`dpA 0 = dpA 2`, `w = 54, V = 435`) | `Startup.tables_run` (`build_dp0_only`) once at startup | Read by `unrank_wots` at layers `0, 2`; guarded (`[65536, 393216)`) all run | `Alias29DpMath.lean:56`, `Alias29StartTables.lean:11` |
| `[0x050000, 0x050040)` | `64` | Top-tree heap slots `0..1` (`heap = 327680`) | Unused heap header (`VTAt` starts at index `2`, `0x50040`) | Unused | `Alias29TreeCommon.lean:28`, `Alias29SrContext.lean:123` |
| `[0x050040, 0x053380)` | `13,120` | Top-tree internal `VTAt` nodes (`327744..340864`, indices `2..411`) | Top-tree `ms_search` (`MsSpec3`) at startup | Root pair at `0x50040` read by `Startup.twoMarks` (`pairAt`) and `ht_open3` | `Alias29SrOuter.lean:13`, `Uniform2752Layout.lean:88` |
| `[0x053380, 0x060000)` | `52,352` | Top-tree `412` leaf values (`Cells`, `340864..393216`) | Top-tree `ht_tree` leaf loop at startup | Guarded (`[65536, 393216)`) across all attempts; read by `ht_open3` / `ht_sign` | `Alias29TreeInvariant.lean:13`, `Alias29SrOuter.lean:29` |
| `[0x060000, 0x067840)` | `30,784` | Retry forbidden bitmasks (`393216..397312` rows; `397312..423680` slots; `reserve` to `424000`) | Zeroed at start (`Startup.clear`); updated by `salt_tail` on retry failures | Read by `Hot.full` on every salt scan; guarded in `Ring.reserve` | `Alias29StartReady.lean:10-12`, `Alias29HotBound.lean:46`, `Alias29RingStable.lean:18` |
| `[0x0a8000, 0x0c8040)` | `131,136` | Ring double buffer (`firstBuf = 0xa8000`, `altBuf = 0xb8020`) & FTS heap (`altBuf - 64·2^h`) | `bgs_sign` writes owner roots at `altBuf`; `msUF` writes internal `VTAt` at `[heap h + 64, altBuf)` | Live across `bgs_sign` and `msUF` (`h ∈ {4, 5, 6}`, `heap h ≥ 0xb7020`) | `Alias29RingBoundary.lean:15`, `Alias29RingSwitch.lean:14-15`, `Alias29RingRoot.lean:64` |
| `[0x100000, 0x110000)` | `65,536` | **`[INFERRED]`** Lower-tree heap (`512` tips × `128` B) | `ht_tree` leaf loop writes `[heap + 64·tip0, heap + 128·tip0)`; `msU` writes `[heap + 64, heap + 64·tip0)` | Live per lower-tree `ht_tree` + `msU` call (`MsUSpec` allows `0x5000 ≤ heap ≤ 0x110000 - 128·tip0`) | `Alias29JointContract.lean:46`, `docs/SignerImage2752.md` §7 |
| `[0x110000, 0x118000)` | `32,768` | `MS_STATE` (`1,024 × 32` B heap-node states) | Zeroed and written by every `ms_search` call | Ephemeral per `ms_search` call (reused one tree at a time) | `Alias29SrSpec.lean:25`, `Uniform2752Layout.lean:90` |
| `[0x118000, 0x124000)` | `49,152` | `MS_HL` (`6,144 × 8` B first-pair heads) | Zeroed and written by every `ms_search` call | Ephemeral per `ms_search` call | `Alias29SrSpec.lean:29` |
| `[0x124000, 0x130000)` | `49,152` | `MS_MARK` (`6,144 × 8` B right-entry marks) | Zeroed and written by every `ms_search` call | Ephemeral per `ms_search` call | `Alias29SrSpec.lean:31` |
| `[0x130000, 0x146000)` | `90,112` | `MS_ES` (`11,264 × 8` B node entry indices) | Written by every `ms_search` call | Ephemeral per `ms_search` call | `Alias29SrSpec.lean:33` |
| `[0x146000, 0x172000)` | `180,224` | `MS_SA` (`22,528 × 8` B merge-sort array A) | Written by `ms_twins` inside `ms_search` | Ephemeral per `ms_twins` call | `Alias29SrSpec.lean:35`, `Alias29SrCall.lean:96` |
| `[0x172000, 0x190000)` | `122,880` | `MS_HN` (`15,360 × 8` B next-pair links) | Written by every `ms_search` call | Ephemeral per `ms_search` call | `Alias29SrSpec.lean:41` |
| `[0x190000, 0x58c000)` | `4,177,920` | `MS_ENT .. MS_ENT_END` (`174,080 × 24` B node entries) | Written by every `ms_search` call | Ephemeral per `ms_search` call | `Alias29SrSpec.lean:39, 43` |
| `[0x58c000, 0x5b8000)` | `180,224` | `MS_SB` (`22,528 × 8` B merge-sort array B) | Written by `ms_twins` inside `ms_search` | Ephemeral per `ms_twins` call | `Alias29SrSpec.lean:37`, `Alias29SrCall.lean:96` |
| `[0x5b8000, 0xdd3000)` | `8,499,200` | `MS_TAB .. MS_TAB_END` (`1,062,400 × 8` B hash buckets) | Zeroed (`ms_ztab`) and written by every `ms_search` call (top tree uses all `8,499,200` B) | Ephemeral per `ms_search` call | `Alias29SrSpec.lean:45-47`, `Alias29SrContext.lean:77` |
| `[0xdd3000, 0xde0000)` | `53,248` | Post-bucket unused gap | Untouched (`0`) | Unused | `Uniform2752Layout.lean:20, 93` |
| `[0xde0000, 0xfcfb00)` | `2,030,336` | Layer-3 sparse WOTS chain cache (`412 × 22 × 224` B) | Written once during top-tree leaf build (`Alias29TreeSparseRun`) | Guarded (`[0xde0000, 0xfcfb00)`) across all attempts; read by `ht_open3` | `Alias29TreeSparseTools.lean:39`, `Alias29RingGuard.lean:21` |
| `[0xfcfb00, 0xff6000)` | `156,928` | Downward-growing runtime stack (`initial_sp = 0xff6000`) | Active call frames (`ht_tree` `112` B, `hs_pre0` `208` B, ring `80` B + `msUF` `192` B = `272` B, `ht_sign` + `ht_tree` + `msU`) | Guard invariant: `0xfcfb00 + 528 ≤ sp ≤ 0xff6000` | `Uniform2752RingConditions2754.lean:33`, `Alias29JointContract.lean:50` |
| `[0xff6000, 0xffb244)` | `21,060` | `signData`: `lut` (`5,265 × 4` B digest rectangle table) | Harness `initialState` (`dataBase = 0xff6000`) | Read-only (`Hot.full` / `decode_hmsg_fields`) | `Alias29Images.lean:15-16, 23` |
| `[0xffb244, 0xffc000)` | `3,516` | `signData`: zero pad (`aligns common to 0xffc000`) | Harness `initialState` | Padding | `Alias29Images.lean:23` |
| `[0xffc000, 0xffe116)` | `8,470` | `signData`: `alphabet` (`510+510+2890+4050+510` B) | Harness `initialState` | Read-only (`bgs_sign` ring tables) | `Alias29Images.lean:17, 22` |
| `[0xffe116, 0xffe7f0)` | `1,754` | `signData`: `common` tail zero pad | Harness `initialState` | Padding | `Alias29Images.lean:22` |
| `[0xffe7f0, 0xfff970)` | `4,480` | `signData`: `ms` (`Pre.RO_MS`, `7 × 640` B `ms_search` tables; `profilePtr = 0xffef70`) | Harness `initialState` | Read-only (`ms_search` tables `k = 0..6`) | `Alias29Images.lean:18`, `Alias29PreWork.lean:15`, `Alias29TreeCommon.lean:17` |
| `[0xfff970, 0xfffa70)` | `256` | `signData`: zero pad | Harness `initialState` | Padding | `Alias29Images.lean:23` |
| `[0xfffa70, 0x1000000)` | `1,424` | `signData`: `ro` (`Pre.RODATA_LO`, `4 × 128` B `roWords` at `+0..+512`, `metaPtr = 0xfffbf0`, constants at `+512..+1424`) | Harness `initialState` | Read-only (`Startup`, `Hot`, `hs_pre0`, `ht_sign`, `msUF`, `msU`) | `Alias29Images.lean:20`, `Alias29PreTools.lean:45`, `Alias29TreeCommon.lean:16` |

*(Unlisted low-memory intervals between `0x000b13` and `0x100000` are unused zeroed RAM.)*

---

## 2. Proposed 2,752 Memory Map and Offer Register Plan

### 2.1 High-Memory Data Relocation (`Δ = -0x15000`) and Decoder Tables

`SplitDecoder` (`src/SplitDecoder.lean`) and `RankFront` (`src/RankFrontData.lean:17-19, 60-63`, `src/RankFrontLayout.lean:24-29`) require `RankFront.data` (`85,248` B = `0x14d00` B) to sit at the very top of memory `[0xfeb300, 0x1000000)` so that `image.data = before ++ RankFront.data` with `before.length % 16 = 0` yields `dataBase image + before.length = 0xfeb300` without editing `RankFront.code` (`li x19, 0xfeb300` at `src/RankFrontCode.lean:22`).

Instead of shifting `signData` (`40,960` B = `0xa000` B) by the raw `-0x14d00` (which would place `dataBase` at `0xfe1300` and alter every 12-bit RV64 `lui`/`addi` low offset), we insert a **`768`-byte (`0x300`-byte, `96`-word) 2,752 read-only constants/table slot** `[0xfeb000, 0xfeb300)` between `ro` and `RankFront.data`, shifting `signData` by the **4 KiB page multiple `Δ = -0x15000` (`-86,016` B)**:

```text
0xde0000 ──┬───────────────────────────────────────────────────────────
           │ Layer-3 sparse WOTS leaf cache (2,030,336 B, unchanged)
0xfcfb00 ──┼───────────────────────────────────────────────────────────
           │ Downward-growing runtime stack (70,912 B = 0x11500 B)
           │   Guard floor: 0xfcfb00 + 528 = 0xfcfd10 <= sp <= 0xfe1000
           │   Offer save area: [F - 64, F) (8 words = 64 B)
           │   ms_search frame: [F, F + 144) (18 words = 144 B)
0xfe1000 ──┼───────────────────────────────────────────────────────────  <-- new dataBase = initial sp
           │ Relocated signData (40,960 B = 0xa000 B, shift -0x15000):
           │   [0xfe1000, 0xfe6244)  lut (21,060 B)
           │   [0xfe6244, 0xfe7000)  pad0 (3,516 B)
           │   [0xfe7000, 0xfe9116)  alphabet (8,470 B)
           │   [0xfe9116, 0xfe97f0)  pad1 (1,754 B)
           │   [0xfe97f0, 0xfea970)  ms (4,480 B; profilePtr = 0xfe9f70)
           │   [0xfea970, 0xfeaa70)  pad2 (256 B)
           │   [0xfeaa70, 0xfeb000)  ro (1,424 B; metaPtr = 0xfeabf0)
0xfeb000 ──┼───────────────────────────────────────────────────────────
           │ 2,752 extra read-only slot (768 B = 96 words, 16-B aligned)
           │   (DrawArithmetic reciprocals/moduli, 2,752 digest constants,
           │    or extra table rows for non-perfect-heap tree 1)
0xfeb300 ──┼───────────────────────────────────────────────────────────  <-- RankFront.start
           │ RankFront.controls (1,536 B = 0x600 B):
           │   [0xfeb300, 0xfeb380)  4 x 32 B layer locators
           │   [0xfeb380, 0xfeb900)  4 x 352 B digit descriptor streams
0xfeb900 ──┼───────────────────────────────────────────────────────────  <-- RankFront.bank
           │ SuffixBank.encode tables (83,712 B = 0x14700 B)
0x1000000 ─┴───────────────────────────────────────────────────────────  <-- MEMORY_BYTES (2^24)
```

Because `Δ = -0x15000` is divisible by `0x1000`, **every address inside `signData` preserves its low 12 bits (`addr mod 0x1000`)**: `lut` (`0xfe1000`) and `common` (`0xfe7000`) remain pure `lui` bases (`low 12 = 0x000`), and every `lui` + `addi`/`ld` pair only decrements its 20-bit `lui` immediate by `0x15`.

#### Complete List of Constants and Bounds That Move Under `Δ = -0x15000`

| Constant / Bound | Where Stated on `main` | 2,754 Value (hex / dec) | 2,752 Value (hex / dec) |
| :--- | :--- | :--- | :--- |
| `dataBase Sign.image` (`image.data.length`: `40,960` $\to$ `126,976`) | `Alias29Images.lean:156`, `Uniform2752TopExit.lean:133` | `0xff6000` (`16,736,256`) | `0xfe1000` (`16,650,240`) |
| `Mode.sp .sign` (initial `x2`) | `Alias29TreeCommon.lean:14`, `Uniform2752TopExit.lean:25` | `0xff6000` (`16,736,256`) | `0xfe1000` (`16,650,240`) |
| `m.frame` (`Mode.sign`, `sp - 112`) and `m.frame + 104` | `Alias29TreeInvariant.lean:58, 79`, `Uniform2752TopExit.lean:72` | `0xff5f90` (`16,736,144`) | `0xfe0f90` (`16,650,128`) |
| `Ring.Conditions.upper` (`sp ≤ ...`) | `Alias29RingGuard.lean:28`, `Uniform2752RingConditions2754.lean:33` | `0xff6000` (`16,736,256`) | `0xfe1000` (`16,650,240`) |
| `Ring.reserve` high-data guard (`... ≤ a.toNat`) | `Alias29RingStable.lean:18` | `0xff6000` (`16,736,256`) | `0xfe1000` (`16,650,240`) |
| `lut` base (`At s ... signData`) | `Alias29PreInput.lean:27`, `Alias29StartReady.lean:18, 35` | `0xff6000` (`16,736,256`) | `0xfe1000` (`16,650,240`) |
| `common` / `alphabet` base | `Alias29Images.lean:22-23` | `0xffc000` (`16,760,832`) | `0xfe7000` (`16,674,816`) |
| `Pre.RO_MS` (`ms` base; literal `16771056` in `RingSupport`) | `Alias29PreWork.lean:15`, `Alias29RingSupport.lean:36, 40, 45` | `0xffe7f0` (`16,771,056`) | `0xfe97f0` (`16,685,040`) |
| `Mode.profilePtr .sign` (`RO_MS + 1920`) | `Alias29TreeCommon.lean:17`, `Alias29TreeInput.lean:56` | `0xffef70` (`16,772,976`) | `0xfe9f70` (`16,686,960`) |
| `Pre.RODATA_LO` (`ro` base; literal `16775792` in `HotRun`/`PreInput`) | `Alias29PreTools.lean:45`, `Alias29HotRun.lean:54`, `Alias29PreInput.lean:14` | `0xfffa70` (`16,775,792`) | `0xfeaa70` (`16,689,776`) |
| `Mode.metaPtr .sign` (`RODATA_LO + 384`) | `Alias29TreeCommon.lean:16`, `Alias29TreeInput.lean:61` | `0xfffbf0` (`16,776,176`) | `0xfeabf0` (`16,690,160`) |
| Stack ceiling in `StackMS`, `TabOK.F`, `OfferHyps` | `Alias29SrContext.lean:105`, `Alias29SrShared.lean:110`, `Uniform2752OfferPieces.lean:62` | `≤ MEMORY_BYTES` (`0x1000000`) | `≤ 0xfe1000` (`dataBase`, `< 0xfeb300`) |

*(Note: updating `Ring.reserve` to `16,650,240 ≤ a.toNat` automatically guards `[0xfe1000, 0x1000000)`, preserving both `signPrefix` and `RankFront.Loaded` across the ring. Lower-tree heap `[0x0f1000, 0x110000)` = `126,976` B fits all three candidate lower trees (`512, 992, 512` tips) cleanly above ring `0x0c8040`. Also, once `SplitDecoder` replaces `unrank_wots` at all four layers, offers never read the WOTS DP count tables at `[0x010000, 0x040000)`.)*

---

### 2.2 Stack Bounds and the 22-Word Decoder Output Window (`[0x4000, 0x40b0)`)

- **Stack window `[0xfcfb00, 0xfe1000)` (`70,912` B = `8,864` words):**
  `Ring.Conditions.lower` (`0xfcfb00 + 528 ≤ sp`) and the new `Conditions.upper` (`sp ≤ 0xfe1000`) keep `sp` inside `[0xfcfd10, 0xfe1000]`. Tightening `StackMS s n` and `TabOK.F` from `sp ≤ MEMORY_BYTES` (`F + 144 ≤ 2^24`) to `sp ≤ 0xfe1000` (`F + 144 ≤ 0xfe1000`) prevents any search or offer stack frame from overlapping `signPrefix` `[0xfe1000, 0xfeb300)` or `RankFront.data` `[0xfeb300, 0x1000000)`.
- **22-word decoder output window at `[0x4000, 0x40b0)` (`176` B):**
  `RankFront.output = 0x4000` (`src/RankFrontData.lean:19`, `li x20, 0x4000` at `src/RankFrontCode.lean:26`) writes `(layer l).plain + 9 ∈ {21, 22}` words into `[0x4000, 0x40b0)`. In Section 1, `[0x4000, 0x41a0)` is used **only** by `coefs` (`Alias29TreeDiv.Lims`) during leaf generation *before* `ms_search` is entered, and is dead throughout `msUF` and `msU` (and outside `Ring.guarded` `< 0x1000`). Keeping `RankFront.output = 0x4000` therefore requires **zero edits to `RankFront.code`**; only the contract write-frames `offR`, `u1R`, `u2L`, `u2R`, and `uMem` (`src/Alias29JointOffer.lean:155, 169`, `src/Alias29JointContract.lean:39`) add `(0x4000, 0x40b0)`, while `CopySpec` copies an accepted word's `21` or `22` digits from `0x4000` to `ADDR_WOTS_DIGS = 0x1260`.

---

### 2.3 Register Save Plan Across `SplitDecoder` (Why the 7-Word Offer Frame Grows)

Comparing `SplitDecoder.clobber` (`src/SplitDecoder.lean:38`, `src/RankFront.lean:41`) against `offClob` (`src/Alias29JointOffer.lean:153`):
- `SplitDecoder.clobber` = `{x1, x6, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22}` (`17` registers).
- `offClob` = `{x1, x5, x6, x7, x10, x11, x12, x13, x14, x15, x16, x17, x26, x28, x29, x30, x31}` (`17` registers).
- **Registers outside `offClob` clobbered by `SplitDecoder` (`7` registers):**
  $$\{\texttt{x8},\; \texttt{x9},\; \texttt{x18},\; \texttt{x19},\; \texttt{x20},\; \texttt{x21},\; \texttt{x22}\}.$$
- **Plus `x1` (`ra`, `8`th register):** `Pair.code` inside `SplitDecoder` executes `jal` to `DigitCaller`, overwriting `x1`, whereas `OneSpecAll` must jump to `s.getReg .x1` when a decoded word fails `Screened` with `j > 0`.
- **Status of `x23`, `x26`, `x27`:** `SplitDecoder` preserves `x23` (which it reads as `l.val = U.y`), `x26` (remaining offers `n`), and `x27` (`UB = 0x4900`). **Important register-plan constraint on `OC`:** because `x23 ∉ offClob`, `OneSpecAll` requires `t.getReg .x23 = s.getReg .x23` on **all** exits (including `hit` and `fail`). Setting `OC2752` to hold `x23 = U.y` (the layer index `0..3`, rather than `2,754`'s `htCarryT U.y`) lets `x23` stay invariant throughout the entire offer with zero save/restore; keeping `htCarryT U.y` in `OC`'s `x23` would make `x23` a `9`th register to restore before `hit` and `fail`.

**Does the offer's stack frame have to grow from 7 words? Yes (by 1 word minimally, or 2 words below `F` for 16-byte alignment, unless `x9` is reloaded from `U.m`):**
- In `2,754`, the stack portion of `offR F pt` (`src/Alias29JointOffer.lean:155`) is `[F - 48, F) ∪ [F + 136, F + 144)` = **`6 + 1 = 7` words (`56` B)** (`u_word` saved `x1` at `F + 136`, and `unrank_wots` allocated `[F - 48, F)` to save `x1, x8, x9, x18, x19`).
- When `SplitDecoder` replaces `unrank_wots`, `SplitDecoder` uses **`0` bytes of stack**, freeing all `7` words — but a direct spill of `{x1, x8, x9, x18, x19, x20, x21, x22}` needs **`8` words (`64` B)**:
  - **Recommended clean layout (`8` contiguous words `[F - 64, F)`, 16-byte aligned, dropping `F + 136` from `offR`):** store `x1, x8, x9, x18, x19, x20, x21, x22` at `-64(x2) .. -8(x2)` immediately before `SplitDecoder` (`8` `sd` instructions; `x2 = F` need not even be adjusted since `SplitDecoder` touches no stack memory) and reload them immediately at `pDec + 292` (`8` `ld` instructions).
    - `offR` stack interval becomes `[(F - 64, F)]` (`8` words instead of `6 + 1 = 7`), and `MsUSpec` / `MsUFSpec` `StackMS s 192` (`144 + 48`) grows by `16` B to `StackMS s 208` (`144 + 64`, matching `hs_pre0`'s `stk s 208`).
    - Wrapping `[8 × sd] ++ SplitDecoder.code ++ [8 × ld]` (`89` words = `356` B) shrinks the net clobber set to `{x6, x10, x11, x12, x13, x14, x15, x16, x17} ⊆ offClob` and preserves `x1 = ra`, making `hclob`, `InvGives`, and `DecoderKeeps'` in `src/Uniform2752OfferPiecesProof.lean` directly dischargeable.
  - *(Minimal `+1`-word variant: keep `x1` at `F + 136` and spill the `7` callee-saved registers at `[F - 56, F)` (`StackMS s 200`). Zero-growth `7`-word alternative: keep `[F - 48, F) ∪ [F + 136, F + 144)` (`StackMS s 192`) by spilling `{x1, x8, x18, x19, x20, x21, x22}` in the `7` words and reloading `x9` after `SplitDecoder` from `*(U.m + 64)` via `x27 = UB` in `2` `ld` instructions.)*

---

## 3. Code-Byte / Cycle Costs, Carry-Source Changes, and Undetermined Items

### 3.1 Code-Byte and Cycle Costs of Each Layout Choice

| Component / Choice | Code Bytes | Data Bytes | Cycles (per execution) | Net Impact / Budget Check |
| :--- | ---: | ---: | ---: | :--- |
| `RankFront.data` at `[0xfeb300, 0x1000000)` + `Δ = -0x15000` shift (`[0xfe1000, 0xfeb300)`) | `+0` B (`lui` upper 20-bit edits in place; `0` extra `addi`) | `+86,016` B (`85,248` B decoder + `768` B 2,752 constant slot) | `+0` cyc | Total `Sign` image `~140.8` KiB `< 1,024` KiB (`MAX_PROGRAM_BYTES`), `> 907` KiB free |
| `DrawArithmetic.code` (`144`-bit divider by `newNX l`, `src/DrawArithmetic.lean:28`) | `104` B (`26` words; replaces `24`-word `div_run` = `+8` B) | `3 × 8` B/layer in `ro` or `[0xfeb000, 0xfeb300)` (`newNX` hi/lo, `reciprocal`) | `31 .. 38` cyc (`+2` cyc over `2,754` `div_run` max `36` cyc) | **Miss-path alert:** `oA (5) + DrawArithmetic (38) + preloaded gate (6) + ret (1) = 50` cyc (`58` cyc if `CarryGate`'s `5`-word constant load runs inline), exceeding `OneSpec`'s `48`-cyc miss cap (`5 + 36 + 6 + 1 = 48`) by **`+2` cyc** (`+10` cyc inline); `48` in `OneSpecAll` should become `50` (and `58` $\to$ `60` in `U1Spec`, still well within `PC = 100` in `MsUSpec`) |
| Cutoff & carry gate (`q < hits * newCT l`, `q % newCT l == cr`) | `12` B (`3` words if `lim, CT, cr` preloaded in `OC2752`; `32` B / `8` words in `CarryGateExample`) | `0` B | `1 .. 6` cyc preloaded (`9 .. 14` cyc inline `CarryGate`) | **Must not use `x5` or `x6` as `remu` scratch** (`x6:x5` holds `rank` for `SplitDecoder`; use `x7` or `x15`) |
| `SplitDecoder.code` (`RankFront.code ++ Pair.code`, `src/SplitDecoder.lean:20, 32`) | `292` B (`73` words; replaces `68`-word `unrank_wots` + `unrank_half` = `+20` B) | *(counted above)* | `≤ [11928, 10968, 11903, 10993]` cyc | **`1,572 .. 2,532` cyc faster** than `2,754` `unrank_wots` (`13,500` cyc) on every decoded draw |
| `8`-register save/restore wrapper (`[F - 64, F)`) | `+64` B (`8 × sd` + `8 × ld` = `16` words) | `0` B (`+16` B stack depth: `192` $\to$ `208` B) | `+16` cyc per decoded draw (`0` cyc on missed cutoff/carry) | Decoded-path total: `50 + 8 + 11,928 + 8 + ~200 (screen) + ~95 (copy) = 12,289` cyc $\le$ `13,848` (`48 + cW1`, **`1,559` cyc spare**) |
| `CopySpec` (`0x4000` $\to$ `0x1260`, `21` or `22` words) | `+24 .. 176` B (`6`-word loop vs `44`-word unrolled `ld`/`sd`) | `0` B | `~44 .. 95` cyc only on **winning** offer (`≤ 1` per tree!) | Zero cost on missed or refused offers (`CopySpec` runs only after `Screened` passes) |
| Layer-3 width-`42` first-digit screen in `ScreenSpec` | `+12` B (`3` words: `ld`, `li 42`, `bgeu` at `U.y = 3`) | `0` B | `+3` cyc per decoded draw | Enforces `d_0 < 42` at layer 3 (`SplitDecoder` itself already unranks into width `42` at layer 3!) |
| Optional removal of `Startup.tables_run` (`0x10000..0x40000` DP build) | `-80` B if `build_dp0_only` dropped | `0` B (`196,608` B RAM freed) | **`-42,005` cyc** at startup | Sound once `SplitDecoder` replaces `unrank_wots` at all `4` layers |

*(Note on `ScreenSpec` at layer 3: `SplitDecoder.Done.total` (`src/SplitDecoder.lean:54`) already guarantees `digits t 3 0 < (layer 3).widths 0 = 42` for every valid rank `z < newNX 3`, so `SplitDecoder` never emits `d_0 = 42` at layer 3; `ScreenSpec` only tests the `9`-chain cover and `starts ≤ 2`!)*

---

### 3.2 Carry Source on Signer and Verifier When Leaf Siblings Are Sent Whole (vs. Divided)

In `2,754`, each layer-`l` sibling leaf node $S_l \in [0, 131 \cdot 2^{119})$ is divided by $\mathrm{CT}_l$ before the search below layer `l`: the quotient $q_l = \lfloor S_l / \mathrm{CT}_l \rfloor$ is stored at `0x10a0 + 16 * l` and packed into signature field `140 + l` (`79 · 2^104` or `78 · 2^104`), while the remainder $c_l = S_l \bmod \mathrm{CT}_l$ goes into `UB + 96` as the search's carry target, and the top public-key quotient $Q_{\mathrm{top}} < \lceil 131 \cdot 2^{101} / (5 T) \rceil$ is sent whole in field `139`. The verifier extracts $c_l = (x_l / N_{\mathrm{HTX}, l}) \bmod \mathrm{CT}_l$ from the layer-`l` WOTS hash and reconstructs $S_l = q_l \cdot \mathrm{CT}_l + c_l$.

At `2,752` ($T = 75{,}723$, $\mathrm{CT} = [54398, 55563, 55713, 55304]$, leaf bit-widths $w = [120, 119, 119, 120]$), $Q_{\mathrm{top}} < 877{,}208{,}925{,}319{,}377{,}476{,}307{,}426{,}383$ carries **$89.5050$ bits** of information and $\prod_{l=0}^3 \mathrm{CT}_l = 9{,}312{,}830{,}696{,}853{,}261{,}648$ carries **$63.0158$ bits**:

1. **Why `carry = S_l mod CT_l` CANNOT be combined with whole siblings `S_l` AND folded field `139` (`radix 94,193,587`):**  
   If fields `140..143` send $S_0, \dots, S_3$ whole **and** field `139` is reduced to $\lceil Q_{\mathrm{top,max}} / \prod \mathrm{CT}_l \rceil = 94{,}193{,}587$ ($26.4892$ bits), then setting $c_l = S_l \bmod \mathrm{CT}_l$ would make the four WOTS carries re-transmit $63.0158$ bits already present inside the whole siblings $S_0, \dots, S_3$, leaving the low $63.0158$ bits of $Q_{\mathrm{top}}$ ($Q_{\mathrm{top}} \bmod \prod \mathrm{CT}_l$) absent from the signature — the verifier could not reconstruct $Q_{\mathrm{top}}$ to check the public key.

2. **What changes under Codec A (whole leaf siblings at `140..143`, four carries folded into field `139`, `+0.02303` bits spare):**
   - **Where the carry comes from on the signer side:** After the top-tree search and accepted message digest determine $Q_{\mathrm{top}} \in [0, 877{,}208{,}925{,}319{,}377{,}476{,}307{,}426{,}383)$, the signer divides $Q_{\mathrm{top}}$ in mixed radix by $(\mathrm{CT}_0, \mathrm{CT}_1, \mathrm{CT}_2, \mathrm{CT}_3)$:
     $$Q_{\mathrm{top}} \;=\; q_{139} \cdot \Bigl(\prod_{l=0}^3 \mathrm{CT}_l\Bigr) \;+\; \mathrm{mix}(c_0, c_1, c_2, c_3), \qquad 0 \le q_{139} < 94{,}193{,}587, \quad 0 \le c_l < \mathrm{CT}_l.$$
     `hs_pre0` and `ht_sign` no longer divide $S_l$ by $\mathrm{CT}_l$ (`4` calls to `divmod_128_64` and the `64`-byte buffer `0x10a0 + 16 * l` are eliminated); $S_0, \dots, S_3$ are packed whole into fields `140..143` (`low = 2^116`, `high = [2096, 1048, 1048, 2096]`), $q_{139}$ goes to field `139`, and $c_l$ goes to `UB + 96`.
   - **Is the search's carry target still fixed before the search?** **Yes.** $Q_{\mathrm{top}}$ depends only on the top-tree root pair (`layer 3`) and the accepted message digest, so all four carry targets $(c_0, c_1, c_2, c_3)$ are fixed at the start of the attempt before any of `msUF` (`l = 0`) or `msU` (`l = 1..3`) runs (satisfying `CarryPath.signer_probability`, `src/Uniform2752CarryTable.lean:45`).
   - **Where the carry comes from on the verifier side:** The verifier unpacks $S_0, \dots, S_3$ whole from fields `140..143` (eliminating per-layer $q_l \cdot \mathrm{CT}_l + c_l$ leaf reconstruction and per-layer `CarryGate` equality checks; it still enforces the cutoff $q_{\mathrm{draw}, l} < 128070 \cdot \mathrm{CT}_l$ and extracts $c_l = q_{\mathrm{draw}, l} \bmod \mathrm{CT}_l$), climbs all four hypertree layers using the whole $S_l$, and at the top of `HT3` reconstructs $Q_{\mathrm{top}} = q_{139} \cdot (\prod \mathrm{CT}_l) + \mathrm{mix}(c_0, c_1, c_2, c_3)$ for the public-key check.

3. **Alternative Codec B (preserving `2,754`'s `carry_l = S_l mod CT_l` and `0x10a0 + 16 * l` inside `2,752` bytes, `+0.02112` bits spare):**  
   If keeping $c_l = S_l \bmod \mathrm{CT}_l$ and per-layer verifier reconstruction $S_l = q_l \cdot \mathrm{CT}_l + c_l$ is preferred (minimal edits to `hs_pre0`, `ht_sign`, and `CarryGate2752`), moving `62` low bits from fields `140..143` into field `139` preserves the exact `2,549`-byte low block (`20,392` bits) and fits the `203`-byte high block (`1,624` bits) with **`+0.02112075` bits spare**:
   - Field `139` ($Q_{\mathrm{top}}$ whole): `low = 2^62`, `high = ⌈Q_top,max / 2^62⌉ = 190,214,365`;
   - Fields `140..143` ($q_l = \lfloor S_l / \mathrm{CT}_l \rfloor$): `low = [2^101, 2^100, 2^100, 2^101]` (`62 + 101 + 100 + 100 + 101 = 464 = 4 × 116` low bits), `high = [1263, 1237, 1233, 1242]`.

---

### 3.3 What Could Not Be Determined From Lean Statements on `main`

1. **Unproved `ht_sign` stack frame depth:** `ht_sign` (`980` B) has no Lean specification on `main`, so its own stack frame size before calling `ht_tree` (`112` B) + `msU` (`144 + 64 = 208` B) is not a Lean constant. While `70,912` B of stack (`[0xfcfb00, 0xfe1000)`) leaves two orders of magnitude of physical room, `Ring.Conditions.lower` (`0xfcfb00 + 528`) would need raising (e.g. to `0xfcfb00 + 640`) if `ht_sign`'s frame exceeds `208` B.
2. **Exact count of `lui` / `auipc` relocation sites in unproved sections:** How many instructions inside `ht_sign`, `pack_sig`, `restore`, and the constant loader reference `[0xff6000, 0x1000000)` is not stated in Lean (under `Δ = -0x15000` each is an in-place 20-bit immediate change costing `0` bytes and `0` cycles, provided code growth does not push any PC-relative `auipc` across a 12-bit offset sign boundary).
3. **Work-window `[0x110000, 0xdd3000)` resize (`Choice P / R / T / X`):** Accommodating candidate tree 1 (`1,983` heap indices needing `63,488` B in `MS_STATE` vs `32,768` B, and `4,801,536` B in `MS_ENT` vs `4,177,920` B) while the top tree's `b = 19` buckets fill all `8,499,200` B of `MS_TAB` cannot be done by a single static shift of `MS_SB = 0x58c000` within `[0x110000, 0xde0000)` (`4,801,536 + 8,499,200` exceeds the `12,677,120` B entry+bucket budget by `623,616` B); it requires either making the `MS_SB` / `MS_TAB` boundary per-table (since tree 1 at `x ≤ 9` uses `≤ 4,227,584` B of buckets, totaling `9.03` MB `< 12.68` MB) or changing profiles/top-tree bucket bits, plus replacing low-bit `Sr.agree` (`src/Alias29SrSpec.lean:77`) by `6`-word / `15`-cycle residue-label matching (`JoinLabelSteps`) at non-power-of-two joins (`124, 78, 90, 131, 120, 17`).

---

## Review notes (a second reader, sources only; added after the proposal)

**A proof cost section 2.1 does not count.** The sign image's data starts at `0xff6000`, the verify image's at `0xffc000`, and key generation's at `0xfffd00`. So the top `0x4000` bytes (the alphabet tables, the search tables, the read-only block) sit at the same absolute addresses in the sign and verify images, and many lemmas use those addresses as plain literals and are shared by both sides or used on both (the field, check and digest-gate families). Moving the sign image's data by `0x15000` splits those addresses: the sign copies move, the verify copies stay. Every shared or literal-addressed lemma then has to take the base as a parameter or be duplicated for the sign side. The proposal counts the move as zero code bytes, which is right for code, but it is not zero proof work. Which individual lemmas are reached from the sign path was not determined.

**The table of moved constants is incomplete.** Its values are right row by row, with cited lines often off by a few. A grep for the same six literals finds them in many files the table does not cite: the stack-top literal in the hot-scan, start-up, retry, ring-exit and initial-state families (about forty files); the frame literal in the retained-search and tree files; the read-only base in the call, check, field, ring and pre-stage families; and nearby addresses inside the moved range that the table omits altogether (the read-only block's constants at +512, +560 and +712, the alphabet sub-table bases, the word just below the stack top). Addresses built arithmetically and immediates inside the packed code words are not covered by a grep at all. Key generation's addresses do not move.

**The carry target is free in the search contracts.** Both proved search contracts take the carry as any value below the layer's modulus; nothing in them or in the lower-layer statements ties it to a node. It is tied to the sibling's remainder in one place only: the layer-0 preparation statement and the ring-side statements that carry its output forward. So taking the carries from the top quotient (the first encoding of section 3.2) would leave the search theorems unchanged and would require restating that layer-0 preparation and its ring-side consumers; for layers 1 to 3 there is nothing proved to change, the tree routine being unproved. Not determined: whether any verifier-side statement reconstructs a sibling from quotient and carry.

**Second review note: the two placements compared (same reader, sources only, line counts by grep).** The shared lemmas are shared because the code is: the message-field decoder and its check are one routine carried in both the sign and verify images, with the table addresses as register contents. Moving the sign data alone would therefore need a second copy of that routine with different immediates and its block proofs rerun or parameterised.

| | Sign data moved down (this proposal) | Decoder tables placed below the sign data |
|---|---|---|
| Stack and frame literals (about 22 files, 45 lines) | change | change (the stack must start below the tables either way) |
| Table-base literals in the sign path (about 19 files, 45 lines) | change | unchanged |
| Alphabet, read-only and search-table literals (about 159 lines in 35 files, 119 of them in 13 shared files) | change, and the shared routine splits | unchanged |
| Decoder side | unchanged | two definitions, one instruction word (same low 12 bits, so only the upper-immediate word), and five placement statements that assume the tables are the last thing in memory, restated with a tail |

So the second placement is cheaper by roughly 200 lines and the code duplication, and nothing on main forces the decoder tables to be last beyond those five statements. Stack room is about 71 KB in both.

**The verify image collides in both placements.** The decoder's loader statements are for the verify image, whose data today occupies the top 0x4000 bytes, overlapping the decoder tables as placed. With the tables below, the verify data can be `tables ++ padding ++ existing data` at a cost of about 24 KB of image and no address changes; with the tables on top, the verify data must move too. Not determined: whether the 2,752 verifier is meant to use this decoder at all. The existing 2,752 verifier examples load no data and imply no memory map.

**Carry, settled.** The only statement that rebuilds a sibling from quotient and carry is in the 2,755 wire specification and has no consumer. The 2,752 verifier-side pieces extract the carry and never rebuild the sibling. The block that stores the carry for the layer-0 search takes it as a parameter; only its call site ties it to the sibling.

**Third review note: against the decoded sign image (a different reader; from a disassembly script that follows every upper-immediate through its uses, static only).**

*Confirmed.* The three rows of section 1 marked as inferred, in address and size. The decoder's scratch window: no section that runs during a search forms an address in `[0x3f00, 0x4200)`, and the proved search contracts bound writes to regions that exclude it; the only user is the coefficient routine, which runs between searches. So the window is idle during a search, and with the plan's copy of an accepted word out of it on a hit the claim holds; anything left only there would not survive to the next leaf evaluation. The register plan: of the seven registers, six are live across the call today and the seventh is reloaded on every path; today only five are saved, in the callee's 48-byte frame, plus the return address. Address formation in the sign code: 17 upper-immediate instructions in 7 sections, 15 with one add and 2 alone, no pc-relative form, and no stored address in the read-only or search tables.

*Corrections to section 1.* The tree routine's own frame is 224 bytes, not at most 208 (224 + 112 + 192 = 528, the constant in the stack condition), which answers the first undetermined item of section 3.3. The layer-0 quotient is stored by the tree routine, not the layer-0 preparation. The first sibling slot is overwritten on every pass and is not kept for the packer. The retry bit tables are written by the start-up section after a miss. The output buffer holds 2,755 bytes. Nine regions in use are missing from the table, among them the salt and the per-layer words at `0x1060` to `0x10a0`, the packer's number and limb array at `0x1800` and `0x1a00` to `0x1fc8`, the 86 saved chain values at `0x25e0` to `0x30a0`, the 36 path items at `0x30a0` to `0x3520`, and the second coefficient buffer at `0x6000`; so the table's closing sentence, that unlisted low memory is unused, does not hold.

**Fourth review note: the verify image scanned the same way (static addresses over all 1,843 words).** The verifier forms ten high addresses in seven sections, all values that also occur in the sign image, nine as an upper-immediate with one add and one alone; no pc-relative form. It forms nothing in `[0xfe1300, 0xffc000)`, the range where decoder tables would sit below its data. Its deepest stack is 208 bytes (the tree check's 160 plus the unranker's 48), so with the stack pointer starting at the data base the lowest stack address is `0xffbf30`. By static formation it reads or writes nothing between `0x40000` and its stack: its low-memory regions are the inputs, the hash buffers, the unpacked fields at the same addresses the signer packs from, and two count tables at `0x10000` and `0x28000`. It has no search routine and never forms the signer's scratch window, control block, heaps, work window or cache. So the placement with tables below the data is compatible with the verifier's code as scanned, provided its stack is moved below the tables as on the sign side. Not checked: computed addresses, the key generation image, and that the verify start state puts the stack pointer at the data base.

## Superseded in part (25 December)

A redone note with the decoder tables below the sign data for both images, the corrections from the third and fourth review notes, the search work window for the candidate trees and the non-power-of-two joins is [SearchWindow2752.md](SearchWindow2752.md) (proposal, unreviewed). Where the two differ, that page is the current proposal.

