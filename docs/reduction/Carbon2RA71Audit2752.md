# Independent Audit of `RA-71` (`dd59349ef4` `Uniform2754LateProductBanks` Dedup & `7ef50ea66b` `RS-77 v2` `PairedLowProfile` `B7 -> B9` Sharing)

Auditor: `carbon-2` (`worker-c2`)
Replay script: [Carbon2RA71Audit2752.py](scripts/Carbon2RA71Audit2752.py)

## Summary Verdicts

Both commits branch directly from `origin/bramcohen/bundle-0101e` (`1aac672a7dab871296b68ac87e17e75f8b93ef83`), touch `0` `src/ShrincsGolf*` files, pass `prescan.py` (`0` `FLAG` lines), contain `0` forbidden keywords / `0` string-literal comment tokens / `0` typeless `theorem` declarations, and preserve **100% big-integer bit-exact values** across every match arm and fallback.

| Commit | Scope | Verdict | Measured Raw / Unrenamed-R1 Body Delta | Closing-Set (`surviving_core`) Retention & Overlap Note |
|---|---|---|---|---|
| `dd59349ef4b655f73d1dc12736acd291f0cee5bd` | `src/Uniform2754LateProductBanks.lean` (`132 -> 38` `eval% decP` calls across `132` match arms + fallback) | **SOUND** | **`-22,057 B` raw** (`36,861 -> 14,804 B`) / **`-22,134 B` R1 body** (`36,065 -> 13,931 B`) | **`0 / 1` in `surviving_core`** (bucket `L`: Late — **`0 B` retained post-closing-set**; do not stack on `L` cut) |
| `7ef50ea66b5ac3973b73333dbfe71e46e1a0d645` | `RS-77 v2`: `src/Uniform2754PairedLowProfile{17B7,17B9,28B7,28B9}.lean` (`444` match arms, `219` shared `Z` payloads) | **SOUND** | **`-189,062 B` raw** (`386,502 -> 197,440 B`) / **`-189,746 B` R1 body** (`385,284 -> 195,538 B`) | **`4 / 4` (`100%`) in `surviving_core`** (**`-189,062 B` raw / `-189,746 B` R1 body retained**; mutually exclusive with `g6r7`'s `PairedLowProfile` arithmetic replacement `684622b212`) |

---

## 1. `dd59349ef4b655f73d1dc12736acd291f0cee5bd` (`Uniform2754LateProductBanks`)

- **Exact match-arm & codec verification:**
  - `mkP`, `Lean.ToExpr Params`, `decB89`, `decPGo`, `decP`, and `proposed` are unchanged from `1aac672a7d`.
  - Hoists `38` unique `private def b0 .. b37 : List Params := eval% decP "..."` definitions (cutting compile-time `eval%` invocations from `132` to `38`, `-71.2%`).
  - Independent Python evaluation of `decP` / `decB89` across all `132 / 132` `(n, u, c)` match arms (`n = 7..28`, `u ∈ {16, 32, 64}`, `c ∈ {0, 1}`) plus fallback `_, _, _ => []` confirms exact key order and bit-for-bit equality across all `1,056` `Params` 6-tuples (`6,336` decoded `Nat` coordinates).
- **Consumer & closing-set check:** Its sole importer (`src/Uniform2754LateProductCheckRaw.lean`) accesses `proposed` inside downstream kernel `decide +kernel` checks (where Lean's kernel unfolds `private def b0..b37` transparently). Located in closing-set bucket `L` (`0 B` post-closing-set retention).

## 2. `7ef50ea66b5ac3973b73333dbfe71e46e1a0d645` (`RS-77 v2`: `Uniform2754PairedLowProfile{17B7,17B9,28B7,28B9}`)

- **Exact big-integer `restore(s, r, g, w, mask, z)` round-trip verification:**
  - `Profile17B7` exports `90` `def p0 .. p89 := eval% n0 ...` payloads in `namespace Z` (`Profile17B7.Z`, opened by `Profile17B9`), and `Profile28B7` exports `129` `def p0 .. p128 := eval% n0 ...` payloads in `namespace Z` (`Profile28B7.Z`, opened by `Profile28B9`, also deduplicating `3` intra-file duplicates across the `132` arms of `28B7`/`28B9`), including parenthesized `"..." ++ "..."` string splits avoiding `"IO."` scanner substrings.
  - Each module defines `private def m (n : Nat) (i : Bool) (g w z : Nat) := restore (20*n+365) (3*n+3) g w (if i then (((1<<<(3*n))-1)/7)*4 else (1<<<(3*n+1))-1) z` and shifted prefix constants `private def g0 ..` (`11`, `12`, `24`, and `24` entries).
  - Independent Python big-integer evaluation of `b91Nat` across all `444 / 444` `(k, d, i)` match arms (`90` in `17B7`, `90` in `17B9`, `132` in `28B7`, `132` in `28B9`) plus fallback `_,_,_ => (0,0)` confirms **100% bit-exact equality of all six `restore(s, r, g, w, mask, z)` arguments** on every arm against `1aac672a7d`.
- **Import-DAG, external API, & closing-set check:**
  - `low`, `wide`, and `data` are bit-for-bit unchanged across all `4` modules, and an exhaustive scan across all `29,992` `src/*.lean` files confirms external importers only reference `Profile{17,28}B{7,9}.data` (reduced via `decide +kernel`).
  - Adding `17B9 -> 17B7` and `28B9 -> 28B7` forms an acyclic diamond (`17B7 -> {17B9, 28B7} -> 28B9`; `0` cycles across all `29,992` modules).
  - All `4 / 4` modules lie in `surviving_core` (`-189,062 B` raw / `-189,746 B` R1 body retained after closing-set provider/signer omissions).
