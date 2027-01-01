# `bookOf` Block-Representative Radix Audit & Moved-Figures Ledger (`2752`)

- **Target Leaves**: `L.3.2` (`Uniform2752InteriorHistoryCertificate.source_check_dates_and_ledgers`), `L.3.4.0` (`Uniform2752InteriorPairBridge2752`), `L.3.4.1` (`Uniform2752InteriorPairAll75`), & `L.3.ASM`
- **Addresses**: [JointLedgerDependencyAudit2752](JointLedgerDependencyAudit2752.md) (`#586`, §`Book selection — NOT SOUND`)
- **Lean Fix**: `bramcohen/carbon-2-joint-glue` @ `6d36b31dc26d136689bb018ecdc241c2c947f2d5` (`bookOf b = if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 8`, with `bookOf_radix_eq` & `bookOf_lookup_eq`)
- **Verification Script**: [JointBookOfRadixCheck2752.py](scripts/JointBookOfRadixCheck2752.py) (`9,695 / 9,704` cases and `75 / 75` pairs move; `+238,532,777` ticks total shift from `1,970,512,257` to `2,209,045,034` ≤ `2,220,768,243`, SHA-256 `4b256c5af133bd0b61c96dee5ae4ffc5205f4a963a0173f8ae991e57f3260183`)

---

## 1. Root Cause & Fix Summary

In Python (`docs/reduction/scripts/Uniform2754WorkerThreeInteriorFold.py:258`), `book = 0 if b == 0 else 1 if b == 1 else 2 if b < 8 else 3` is a **0..3 tuple index** into `CH.BOOKS = (("top", 255), ("second", 255), ("middle", 1445), ("last", 2025))`, so `book = 3` selects `(2025, last)` at blocks `b ∈ {8, 9, 10}`.

In Lean (`src/Alias29Paths.lean:12–13`), however, `Paths.radix (b : ℕ)` and `Paths.lookup (b : ℕ)` take the **actual block index `b ∈ 0..10`**:
```lean
def radix (b : ℕ) := if b < 2 then 255 else if b < 8 then 1445 else 2025
def lookup (b : ℕ) := if b = 0 then top else if b = 1 then second else if b < 8 then middle else last
```
Passing `3` instead of `8` for `8 ≤ b` in `Uniform2752InteriorJointLedgerBuild.bookOf` caused blocks `8, 9, 10` to evaluate `Paths.radix 3 = 1445` and `Paths.lookup 3 = middle` (omitting tokens `1445..2024` and mispricing the remaining tokens against `middle` rather than `last`).

Setting `bookOf b := if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 8` (`6d36b31dc2`) restores exact agreement across all `b : ℕ`:
- `bookOf_radix_eq (b : ℕ) : Paths.radix (bookOf b) = Paths.radix b`
- `bookOf_lookup_eq (b : ℕ) : Paths.lookup (bookOf b) = Paths.lookup b`

---

## 2. Full `L.3` Codebase Consumer Audit Across Active Branches

We audited every occurrence of `bookOf`, `Paths.radix`, `Paths.lookup`, `jointLedgers`, `fastJointData`, and `fastJointKernel` across `origin/main` (`83ffe37e47`) and all active `L.3` branches:

| Branch / Module | How Block Book / Radix Is Consumed | Status & Action Required |
|---|---|---|
| `origin/main` (`src/Uniform2752Interior*`, `src/Alias29Paths.lean`) | `Paths.radix b` and `Paths.lookup b` take actual block index `b`; `bookOf` is not yet on `origin/main`. | **Clean** |
| `src/Uniform2752InteriorHistoryTape.lean` (`opus-b1-joint-staged`, `neon-1-joint-prefix`, `carbon-2-joint-glue`) | `abbrev Digit (i : Fin 11) := Fin (Paths.radix i.val)` uses actual block `i.val`. | **Clean** (`bookOf_radix_eq i.val` bridges directly) |
| `src/Uniform2752InteriorJointPhysicalRank.lean` (all `L.3` branches) | `observed` calls `rankAtom b.val ((splitRanks r.2).1 b) ...` at actual block `b.val`. | **Clean** (`bookOf_radix_eq` & `bookOf_lookup_eq` identify `bookOf b.val` with `b.val` at `b.val ∈ 8..10`) |
| `src/Uniform2752InteriorJointTailFits.lean` (all `L.3` branches) | `tailFits` uses `radix b ^ (c + m + forced M + 1)` at actual block `b`. | **Clean** (matches `rawTailStep`'s `Paths.radix (bookOf b)` via `bookOf_radix_eq b`) |
| `bramcohen/carbon-2-joint-glue` @ `6d36b31dc2`: `src/Uniform2752InteriorJointLedgerBuild.lean` | **Sole definition & caller of `bookOf`** (`buildMaskIn`, `buildMatIn`, `blockAtoms`, `rawTailStep`, feeding `jointLedgers`). | **FIXED @ `6d36b31dc2`** (`bookOf b = 8` for `b ≥ 8`, plus `bookOf_radix_eq` & `bookOf_lookup_eq`) |
| `bramcohen/opus-b1-joint-staged` & `b85406219b`: `src/Uniform2752InteriorJointLedgerBuild.lean` | Still carries pre-fix `else 3` from `f5232030e8`; `Uniform2752InteriorPairBridge2752.lean` (`b85406219b`) imports `jointLedgers` without hardcoding `3` or `8`. | **Must cherry-pick / merge `6d36b31dc2`** before building `L.3.2` or `L.3.4.1` (`astra-w22` notified) |
| `7b82f55c1e` (`L.3.1` `Uniform2752InteriorQuotedAssembly.lean`) & `neon-1-joint-prefix` | Does not define or reference `bookOf`. | **Clean** |

---

## 3. Exact Inventory of Every Figure That Moves vs Stays Invariant (`bookOf = 3` → `bookOf = 8`)

### 3.1 Sub-Object & Operator Figures Across Blocks `0..10`

| Quantity | Blocks `b ∈ 0..7` | Blocks `b ∈ {8, 9, 10}` (`bookOf = 3` → `bookOf = 8`) | Verdict |
|---|---|---|---|
| `bookOf b` | `0, 1, 2, 2, 2, 2, 2, 2` | `3, 3, 3` → **`8, 8, 8`** | **MOVES (`3/11` blocks)** |
| `Paths.radix (bookOf b)` | `255, 255, 1445×6` | `1445` → **`2025`** (`+580` words/block) | **MOVES (`3/11` blocks)** |
| `Paths.lookup (bookOf b)` | `top, second, middle×6` | `middle` (`375` distinct 16-bit words) → **`last`** (`315` distinct 16-bit words) | **MOVES (`3/11` blocks)** |
| `bookK b`, `bookL b`, `bookBefore b`, `bookAfter b`, `Dated.before b` | `(29,7,33,18,28)`, `(7,4,18,12,18)`, `(4,4,12,12,12)×6` | `(4, 4, 12, 12, 12)` → `(4, 4, 12, 12, 12)` | **INVARIANT (`0/11` move)** |
| `bandRates k q c`, `StrictTerminal.fastTerminalVec`, `Dated.sieveTable`, `Boundary.binomial` | Identical | Do not read `bookOf` | **INVARIANT (`0` move)** |
| `bookProfiles (bookOf b)` (`16` bitset groups) | Identical | **`16 / 16` bitset groups move** (`1,838` `(profile, mult)` entries summing to `1,445` → **`1,559` entries summing to `2,025`**) | **MOVES (`16/16` groups at `b ≥ 8`)** |
| `Core.masks coreK P (buildMaskIn b sup d)` (`48` valid `(sup, d)` tables, `4,880` `(c, m, h)` cells) | Identical | **`48 / 48` tables move**; **`4,542 / 4,880` cells move** (`338 / 4,880` cells stay invariant, e.g. `m = 0` all-zero exit cells) | **MOVES (`4,542/4,880` cells at `b ≥ 8`)** |
| `buildMatIn.core`, `aCore` (`plain`, `free`, and active `forced` operators) | Identical | Move at blocks `8, 9, 10` (note: because `c.2.2 ≤ 27` and `last ≤ 6`, `c.2.2 + last ≤ 33`, so `free`/`forced` locals appear at `b = 8` (`days 32, 33`) when `j ∈ {27}` nontriple, while `plain` moves at all `b ∈ {8, 9, 10}`) | **MOVES at `b ∈ {8, 9, 10}`** |
| `buildTailIn`, `Core.tail`, `Core.tailExact`, `tailRowsAt`, `tailEntriesAt`, `tailTotal` | Identical | Do not read `bookOf` (`0 / 240` `(sup, d, hi, lo)` tables move) | **INVARIANT (`0/240` move)** |
| `blockAtoms`, `tailMaskCounts`, `rawTailStep` (`b = 8`, `M.last = false`) | Identical | Both numerator (`tailMaskCounts` quiet vs loud split) and denominator `n * (16*n)^(c_in+m+forced)` change: **`130 / 150` `(c_in, m_arr, c_out)` cells move** at `sup = 15, force = 0` | **MOVES at `b = 8` (`130/150`)** |
| `rawTailStep` (`b ∈ {9, 10}`, `M.last = true`, `required M = 0`) | Identical | `tailMaskCounts` returns `(tot, 0)` where `tot = n^(1+c_in+m+forced) * tailPoly[c_out]` by conservation; `n^(1+c_in+m+forced)` cancels out of `tot / den_m`, so **`0 / 150` cells move**! | **INVARIANT at `b ∈ {9, 10}` (`0/150`)** |
| Backward DP vectors `(V, Z)` at blocks `b ∈ 0..7` | Matrices at `b ≤ 7` unchanged, **but incoming `V` from block `8` moved**! | Propagate the block-`8..10` `Core.core` shift down to block `0` | **MOVES on `9,695 / 9,704` bands** |

### 3.2 Global Band & 75-Pair Budget Figures (`bookOf = 3` vs `bookOf = 8`)

| Global Metric | Buggy `bookOf = 3` (`1445, middle` at `b ≥ 8`) | Corrected `bookOf = 8` (`2025, last` at `b ≥ 8`) | Exact Delta (`bookOf = 8` − `bookOf = 3`) |
|---|---:|---:|---:|
| Priced bands `c ∈ cases selected k q` moved | — | — | **`9,695 / 9,704` move** (only the `9` exact-zero bands stay `0`) |
| Priced `(k, q)` pairs `pairY` moved | — | — | **`75 / 75` pairs move** (`pairY_book8 > pairY_book3` on all `75` pairs) |
| Pair ceiling sum `∑ ceil(W * pairY / (u^q * 2^200))` | `1,970,512,257` | **`2,209,045,034`** | **`+238,532,777` ticks** (`+227.482583 µG`, measured) |
| `cs75` ceiling table (`tickSum cs75`) | `2,220,768,243` | **`2,220,768,243`** | **INVARIANT (`0` move; `75/75` pairs still `≤ cs75` with `+11,723,209` ticks slack)** |
| `⌈257 * exactSum fastJointKernel⌉` (cap `572,283,269,120`) | `506,421,641,708` | **`567,724,565,387`** | **`+61,302,923,679`** (still `4,558,703,733` below cap) |

*Why the audit caught a genuine soundness bug even though `cs75` itself did not change*: With `bookOf = 3`, `fastJointKernel` was **artificially underpriced by `238,532,777` ticks (`~10.8%`)** because blocks `8..10` evaluated the smaller `1,445`-word `middle` alphabet instead of the physical `2,025`-word `last` alphabet. Hence `PairBound` on `bookOf = 3` would have passed easily while `SourceCheck` (`L.3.2`) would have been **unprovable/false** at blocks `8..10`! Fixing `bookOf` to `8` increases `fastJointKernel` by `+238,532,777` ticks to its true physical value `2,209,045,034`, which **both** matches `Paths.radix b` / `Paths.lookup b` at blocks `8..10` **and** remains `11,723,209` ticks below `cs75` (`2,220,768,243`).

---

## 4. Complete 75-Pair Moved-Figures Table (`bookOf = 3` → `bookOf = 8`)

All 75 rows below are verified by [JointBookOfRadixCheck2752.py](scripts/JointBookOfRadixCheck2752.py) (`cases_sha256 = 4b256c5af133bd0b61c96dee5ae4ffc5205f4a963a0173f8ae991e57f3260183`):

| `k` | `q` | Moved Bands | `pairY` (`bookOf = 3`, hex) | `pairY` (`bookOf = 8`, hex) | Pair Ceiling (`bookOf = 3`) | Pair Ceiling (`bookOf = 8`) | Delta Ticks (`8` − `3`) | `cs75 k q` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0` | `4` | `46/50` | `0x849b83587270df17cd777` | `0xa3b266d64a34ba824add7` | `2,129` | `2,628` | `+499` | `2,967` |
| `0` | `5` | `50/50` | `0x4a8a0cb22cef3646bae04f3` | `0x5a473b3827b8cd7c8ca82b7` | `38,260` | `46,339` | `+8,079` | `51,058` |
| `0` | `6` | `50/50` | `0x1f288cb5198dbaabc8a2c2586` | `0x2522851899f87fa837bbd5a3e` | `426,178` | `507,923` | `+81,745` | `551,535` |
| `0` | `7` | `53/53` | `0x7eb200207d8242640b2dd75f90` | `0x95136b794d7ecec4ef429f61bb` | `2,473,821` | `2,910,818` | `+436,997` | `3,212,286` |
| `0` | `8` | `78/78` | `0x7e8be6dc8b087c2152084683e26` | `0x93a466973e640a92ac5539f1b58` | `3,086,439` | `3,600,958` | `+514,519` | `3,897,056` |
| `0` | `9` | `98/98` | `0x96bddb576ba15ad17a76d7d4bcfb` | `0xb1f31bcdd0b6022dc92c2c4f8af7` | `4,082,143` | `4,818,946` | `+736,803` | `5,064,699` |
| `0` | `10` | `114/114` | `0xd79485f8c4e87c54288f0901101ef` | `0xfe458dffcb0de73cc7f6b54692efd` | `5,833,829` | `6,880,862` | `+1,047,033` | `7,022,851` |
| `0` | `11` | `127/127` | `0x190cc297cb5346109a93f77084d8836` | `0x1d698275cd99ac2a7d1c916e4820ee1` | `9,853,156` | `11,569,033` | `+1,715,877` | `11,768,961` |
| `0` | `12` | `146/146` | `0x30140e8d4cd2741bd2b96620c570982a` | `0x384e9c5a22442bbf47cee4f01b502398` | `15,748,413` | `18,443,793` | `+2,695,380` | `18,612,618` |
| `0` | `13` | `168/168` | `0x60573b3acc9c4842dc1154a8fa755397e` | `0x70608b4a975ddb62544583776488a8e25` | `24,257,840` | `28,295,673` | `+4,037,833` | `28,594,227` |
| `0` | `14` | `184/184` | `0xcd680d58d175de3f2bead4d082d3626b34` | `0xee5afc96cb403d567d31c8fe4f2ab2a038` | `36,916,996` | `42,838,800` | `+5,921,804` | `43,254,278` |
| `0` | `15` | `200/200` | `0x1b105b0e09e92d6d857539b54cccb9e9e92a` | `0x1f3c771c9d1e9c436ec482e70fa6cff6b442` | `51,847,689` | `59,840,785` | `+7,993,096` | `60,186,537` |
| `0` | `16` | `212/212` | `0x3d49d05c763894a74256b43da99b571865955` | `0x465c075c93c6fb1dccbba2789fada4970555d` | `73,332,287` | `84,186,038` | `+10,853,751` | `84,648,084` |
| `0` | `17` | `217/217` | `0x83799b5f1404da9e1a7dc46ceb57587f174d90` | `0x9619cf64f879001c4bcce123f532ade2d41506` | `92,471,935` | `105,572,242` | `+13,100,307` | `105,792,250` |
| `0` | `18` | `226/226` | `0x11a8fe4c0d5525b285874911439d770b7f9d1f77` | `0x140dab4df6c6d2349c360e8cee03b387d450b2a9` | `110,333,209` | `125,285,341` | `+14,952,132` | `125,578,544` |
| `0` | `19` | `234/234` | `0x274f1f486e41b3e49417f70f8a9d2cfbc46e5729c` | `0x2c62048daad7d95f7fed10baae6a6cf3d2088054b` | `129,166,450` | `145,838,585` | `+16,672,135` | `145,946,976` |
| `0` | `20` | `240/240` | `0x5708439afc14b38b8eeb62f9361e72f5f1db3e70d8` | `0x61bf4a946c220e880739c37652c8ed077b08eb47c8` | `142,891,209` | `160,483,212` | `+17,592,003` | `160,592,153` |
| `0` | `21` | `241/241` | `0xc1d4970d9f177fef58ca9aed4ce64d62b26b1a6a540` | `0xd896a53a31f4971e4ad3b3ed1caf9ad188e070a1e8a` | `151,434,909` | `169,215,192` | `+17,780,283` | `169,350,537` |
| `0` | `22` | `236/236` | `0x1a189ae91c9903d2bb7a8c83a0dd52f4f8ab8fbbd11ac` | `0x1d08765cf34aef897b0495abbaeaf07a6b07a0435b6d8` | `148,175,150` | `164,851,268` | `+16,676,118` | `164,986,658` |
| `0` | `23` | `224/224` | `0x2b7f81f23ea6c38bffb6a66752e6819740c22bacab57be` | `0x3059282ac2d0a1af978f92aa8d3ac7fb853485ef2d5d1d` | `107,309,940` | `119,275,386` | `+11,965,446` | `119,561,937` |
| `0` | `24` | `220/220` | `0x60356c719b39bb90ad2e802b14833d730d3c1ab11327141` | `0x6a91717b64f47afb2de2efed860acf5f8620ce189fe6f37` | `98,825,981` | `109,467,255` | `+10,641,274` | `109,612,373` |
| `0` | `25` | `212/212` | `0xc03c285c4a951f6eb26271562de529fc65dd44c65025f35d` | `0xd420c257bd497f3ca857214acc81280415d5fc019fa20b0f` | `78,930,977` | `87,098,959` | `+8,167,982` | `87,253,211` |
| `0` | `26` | `207/207` | `0x1870f3484710f517f4ba6c4e8fcc94c831095bc212e0e50306` | `0x1ae4ab92d85227dcb8109e60d2bac5129e79e1545636f4a791` | `61,713,846` | `67,905,202` | `+6,191,356` | `68,062,300` |
| `0` | `27` | `201/201` | `0x39dc32bb6f66ee713382f0df69075b6c96ec53d9728f61f0371` | `0x3f69482a143cec1557a812e2b525718a510303f324dc4a9a1df` | `54,072,176` | `59,259,866` | `+5,187,690` | `59,420,111` |
| `0` | `28` | `199/199` | `0x876561a85eba3fa9218d998cfa0e763e85ef424d12d9d3a2aca2` | `0x93d96a5fe8857759fd62ab87cba977310633974fa26ef54fad89` | `45,158,589` | `49,312,120` | `+4,153,531` | `49,507,255` |
| `1` | `4` | `48/51` | `0x19498ee8127878f6dcdcc9` | `0x1f2c84833e7e786708ce58` | `85` | `105` | `+20` | `125` |
| `1` | `5` | `51/51` | `0x1d765a9048033ffa20415ec2` | `0x23a8ba049b069bc707717d69` | `1,740` | `2,106` | `+366` | `2,402` |
| `1` | `6` | `51/51` | `0x1932ec781177960b2268d7b208` | `0x1e0556f0dd85d3bc5d9fb510be` | `21,821` | `25,996` | `+4,175` | `28,989` |
| `1` | `7` | `51/51` | `0x117ab697520be1b94e767d2bef16` | `0x148afe5511c11faabbb3c1044b25` | `190,258` | `223,604` | `+33,346` | `246,342` |
| `1` | `8` | `51/51` | `0xa3c767d1bc72a20a36010ae72a9a5` | `0xbe38d1c04d810d76dd8d6fa7d2372` | `1,225,466` | `1,423,325` | `+197,859` | `1,444,635` |
| `1` | `9` | `64/64` | `0x22c9441389fd7d362220a410e3db9b3` | `0x280632b25b24b8ee36cddea76d77f1b` | `2,544,750` | `2,927,932` | `+383,182` | `3,047,211` |
| `1` | `10` | `86/86` | `0x366623b7701b7b256f8bf4242349e288` | `0x3e3597f15b75d8fdf996d3adb03bd8c3` | `2,188,499` | `2,502,714` | `+314,215` | `2,919,533` |
| `1` | `11` | `99/99` | `0x71fe3e774a85272094600a0038c0fb17b` | `0x851dccca136f813e159700f273424366b` | `2,292,763` | `2,677,392` | `+384,629` | `2,816,488` |
| `1` | `12` | `102/102` | `0x1cbd5bf6d2d0945277a0f9350951e58dc53` | `0x215fce7b129230c0a6e8ced4181e6ee95bd` | `4,238,643` | `4,922,166` | `+683,523` | `5,031,196` |
| `1` | `13` | `110/110` | `0x6ae603e681aa8b4557ecdc3f94bc38fe3d6f` | `0x7b664a81367bbf2281928e1d05286903128c` | `6,669,586` | `7,699,117` | `+1,029,531` | `7,917,636` |
| `1` | `14` | `124/124` | `0x16e328e3d99320c96ea92a4b5dd4e81b21669e` | `0x1a508239da1fa6201bcafd321c16b12b0713c9` | `8,975,122` | `10,319,054` | `+1,343,932` | `10,388,030` |
| `1` | `15` | `134/134` | `0x577f7edd3162389461eb8c5dc8a1b51ae79ebdf` | `0x641de946aff29a91454c9c8eca4046048c56853` | `12,579,917` | `14,394,170` | `+1,814,253` | `14,482,458` |
| `1` | `16` | `143/143` | `0x16446d5b65788e224e89003708627a866b301b408` | `0x195d6720bdb6db15575a37f275e23945cf7a705ac` | `17,606,486` | `20,055,691` | `+2,449,205` | `20,427,540` |
| `1` | `17` | `160/160` | `0x54cf233945925216278991f1b6aa78479f8e82aab9` | `0x6046bfcad1b5c81dc6764c9ba9073e24ed1dea8cd7` | `21,693,255` | `24,626,449` | `+2,933,194` | `24,797,455` |
| `1` | `18` | `171/171` | `0x1617f19874ff91ac4fe2466cdb5dc5aa23eab6296c01` | `0x18f74f696a4bc869fb8692bcb177ebdddcb88267cbe8` | `27,626,158` | `31,218,016` | `+3,591,858` | `31,502,097` |
| `1` | `19` | `186/186` | `0x5ec6ed5f84039960ec1812050646ab2e243e0c4dfe91d` | `0x6a931c9d81bd05d68b57552fb05779c65c10611143b46` | `34,302,895` | `38,572,828` | `+4,269,933` | `38,805,614` |
| `1` | `20` | `198/198` | `0x199f2257dae9f37114dccfb602dbf03e9c1873888fcecf3` | `0x1cae43050c94efaa216f9c082e4a688927d07e59e768c06` | `40,799,032` | `45,670,231` | `+4,871,199` | `45,735,612` |
| `1` | `21` | `203/203` | `0x726a06f7b9f7b0abfa54be546065c62e24df79e01a2d342e` | `0x7f7c6d5df940f3cfa44452672a5c01d27b433b9d1dc75272` | `47,712,218` | `53,163,362` | `+5,451,144` | `53,248,078` |
| `1` | `22` | `205/205` | `0x1efb32de4bf760e592d9aa3af5eeda1b82a4945d418c76c360` | `0x22614d9ae8abdfaa93bfd039dd18522c2d5bbadcdd98166dbe` | `51,673,960` | `57,342,931` | `+5,668,971` | `57,546,385` |
| `1` | `23` | `194/194` | `0x693019ebe5fc8c26219216bbfc7e4b8fe5431d80b0894c7feb8` | `0x7494ef0d237f708e3cced58fd10397d590e281f759bcd26ae51` | `41,950,446` | `46,494,488` | `+4,544,042` | `46,661,788` |
| `1` | `24` | `195/195` | `0x1d5628ca1cc065f4865884080f63def0ee4a82603176fdb136bd6` | `0x2068c5ab4d05dcc189eb9e49c8cf433afc05ebd2f0fa1d49100cd` | `42,895,776` | `47,388,672` | `+4,492,896` | `47,611,078` |
| `1` | `25` | `191/191` | `0x76c5086981f6aeb34c62915f6e8162203e1f1484afabfb54167d72` | `0x82b743239c2318eec9f4d93b7a21482f77dfb5e0ef5022d99db2d7` | `38,202,926` | `42,045,490` | `+3,842,564` | `42,314,120` |
| `1` | `26` | `191/191` | `0x1e3a5fba577b9f78aeb14ebb5dd0d9a8a50726919b29241f3f76550d` | `0x212f71bef16ae0ceab4e77c9127482150235bdc63a466c482c0c56b4` | `32,905,862` | `36,125,150` | `+3,219,288` | `36,457,016` |
| `1` | `27` | `190/190` | `0x8fd36cb5d541cb311cda81bd23e9547f7ae6b0882c0d8fdd35f7cc8be` | `0x9d4ad6294456ed0b1c7f6cf5c480c49508970f62c801691da1b7ea317` | `31,890,591` | `34,876,515` | `+2,985,924` | `35,299,189` |
| `1` | `28` | `193/193` | `0x2927a49f5ef01cdd7de05f03bd597be408af8fa55adfb222fd15985fc74` | `0x2cde982891a0400c57312936f75d0e4f9591eb2e839d2fbe21739dae33a` | `28,677,042` | `31,265,443` | `+2,588,401` | `31,753,215` |
| `2` | `4` | `50/52` | `0x82a9861cbc69d2a291f3a1` | `0xa117ff7cfcf848b2ce391d` | `1` | `1` | `+0` | `2` |
| `2` | `5` | `52/52` | `0x1255adf8824a9a6e2f82437a7` | `0x16310fd9fa847a4407d924147` | `16` | `19` | `+3` | `22` |
| `2` | `6` | `52/52` | `0x1eb06d7f804a5bbede040baf621` | `0x248fcaa14388e4abed3a7bd5df2` | `193` | `230` | `+37` | `258` |
| `2` | `7` | `52/52` | `0x29e38a4fd55bf63481f1d6f5a5f93` | `0x313ae3b01d66adb03a5be5285f2ba` | `1,671` | `1,964` | `+293` | `2,170` |
| `2` | `8` | `52/52` | `0x3096e857b36ffb43884b692ebe270df` | `0x386ef85b98493b770981678f19e4d21` | `10,761` | `12,498` | `+1,737` | `12,729` |
| `2` | `9` | `52/52` | `0x3242ca1b3fa50588ff6070544ad8b22f4` | `0x39c473e2cd147a65d4553dc1c05867275` | `54,943` | `63,149` | `+8,206` | `64,359` |
| `2` | `10` | `52/52` | `0x2e4bbbc73a1869211c13d58c66d88127f38` | `0x34ba4aa845467532c2930806bd11ba00573` | `224,826` | `256,061` | `+31,235` | `269,060` |
| `2` | `11` | `52/52` | `0x280cba0f6988f2909bfad461091d44db48191` | `0x2d3da98c9bdebab5450bff2c93459eb7c49fb` | `785,480` | `887,292` | `+101,812` | `965,926` |
| `2` | `12` | `54/54` | `0x1d806699e91c1e8353cbb9b6a0b52d4c212d3f0` | `0x211216695789d6d03941b3edc378412f1f2b933` | `2,142,055` | `2,401,200` | `+259,145` | `2,612,666` |
| `2` | `13` | `66/66` | `0xbbb255fe04b68bdda296bd9acb7e28eaf1b6a663` | `0xd0e2aceae656eab4e78a902c73da476d67d5be90` | `2,910,790` | `3,239,386` | `+328,596` | `3,603,951` |
| `2` | `14` | `88/88` | `0x1f18379e97a374f0f89a99b49db575614dc74ff049` | `0x224a473c9afe7641147bd8c15ec2ffccdcb7256846` | `1,530,184` | `1,687,439` | `+157,255` | `1,872,417` |
| `2` | `15` | `99/99` | `0x49a4e013a2449367558ebc5435f3f3cd5b6d646ee98` | `0x517bd6af7fb4b785c6624ea813caaa6d8c867a50e9a` | `670,838` | `742,251` | `+71,413` | `798,011` |
| `2` | `16` | `102/102` | `0x1014ac1509406bd745a1ff6562dda2f8790ce2a8604e8` | `0x122c8cb4e10ce059a82639770731d862a9e3e58605f46` | `406,723` | `459,667` | `+52,944` | `521,547` |
| `2` | `17` | `102/102` | `0x92d33cc2f56126f28e94833d651f5f1dd8c567a6da28a6` | `0xa4b4e35979377025eb2e563f54bae0fa2e1110d1a2803e` | `606,535` | `680,404` | `+73,869` | `790,235` |
| `2` | `18` | `103/103` | `0x4695ef961586e59d29904541735d8efd8fa1ebfc6d4a81b6` | `0x4f11f468d3581f3ac86b123fb69263542c393a5bfa650354` | `719,668` | `806,172` | `+86,504` | `826,465` |
| `2` | `19` | `103/103` | `0x2c44b379c94cf7c78c5b3b892e9436184c8d55be351242be55` | `0x312d04c519f85a879083c995a628966298acb5660c4632c4ea` | `1,055,328` | `1,172,319` | `+116,991` | `1,218,044` |
| `2` | `20` | `104/104` | `0x19914ce661f4187560b58452d3a87aefe7cc83e840ac08cb2abf` | `0x1c3213cb63f09ac59fd9a8fb131148ecf765bb7989eaa380f473` | `1,353,897` | `1,493,061` | `+139,164` | `1,532,298` |
| `2` | `21` | `106/106` | `0xe34c1264db71e37b825b17fd97cce24b7ea59a3c64e5dcc1cf7b2` | `0xf8eff46528f5b2a14ef70e3e4be1bd06c1fcc037684986914fdaa` | `1,591,413` | `1,742,926` | `+151,513` | `1,807,124` |
| `2` | `22` | `109/109` | `0x77c413f6f7ed22dc6833f71db8c53bcbdcf6b22f31fb5fecca0e187` | `0x8274fbf7c7c14c387bc67f2c958fd117c82bdb05f21dc20f61d8314` | `1,693,292` | `1,844,446` | `+151,154` | `2,052,805` |
| `2` | `23` | `107/107` | `0x35441c05c58a5407b2e0ce8bdc68751c4342709149dd16101fa8f0e09` | `0x39e70f31df12ec1bb132d8ce3997b0de6539d083c1ac3295ee13a09d0` | `1,454,633` | `1,581,251` | `+126,618` | `1,765,689` |
| `2` | `24` | `108/108` | `0x203395557cdf8eab4fdd9c43907db70209315b50a00487a1ce790ed5d81` | `0x22cf1d2e12c9fa2d8a6e4f2b2d321040c25bffffb7d907bad29a5a3dfaa` | `1,627,796` | `1,759,608` | `+131,812` | `2,010,571` |
| `2` | `25` | `112/112` | `0xde0660be11599cd56cf21f93ddfacbd054399e4aacca69d49f650b9cd84b` | `0xef4cfaccd13ce2abb09be218cce5c3877efdd21f431d2bf511d0c6588601` | `1,246,516` | `1,343,508` | `+96,992` | `1,501,595` |
| `2` | `26` | `113/113` | `0x7748b31a3ef156246ceea2f4dab7c69699d7811042813fa00b641efdf67861` | `0x801370303b0ebfdc47c05db082a39121e7e2b93c1f18c0401e28b394c1847e` | `1,144,293` | `1,228,635` | `+84,342` | `1,276,600` |
| `2` | `27` | `114/114` | `0x4b0b5b38f80037d1a651ee1516ab6500ec1f5adcf5fb5695d3555de7b67e1b71` | `0x50344b6c4cf63c01dbcfbac86cc7a8cfbd43e0586f54721e9a8c8cc4e20802d2` | `1,184,518` | `1,265,964` | `+81,446` | `1,307,753` |
| `2` | `28` | `117/117` | `0x21d28cab2263b68045f918ef9a061db6a4ac1d5aa5f7323ef1e31fd09bb25c5e31` | `0x242741021eed3bcaf7d490404f8b831160b5076cd46f09c4bcc3a81d2f9115e031` | `847,039` | `905,412` | `+58,373` | `940,252` |
