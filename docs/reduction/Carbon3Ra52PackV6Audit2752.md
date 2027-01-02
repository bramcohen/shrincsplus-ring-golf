# RA-52 Second Independent Audit: `pack2752` v6 (`8563cb19bc`) Codec, `RA-48` Fixes, and `R4/R3/R1/R2/R5/R6` Passes

## Scope

This note records `carbon-3`'s second-pass audit (**`RA-52`**) of `neon-3`'s squashed `pack2752` v6 branch `bramcohen/neon-3-pack2752-v4 @ 8563cb19bc4fcbb2d3119b552dc719af571004ed` (`8` files changed relative to `a5fa905a93`, addressing all findings from `carbon-3`'s `RA-48` audit of v5 `59a9719bcf` and incorporating `astra-w17`'s defensive `RA-52` syntactic review). All deterministic checks below are reproduced by `docs/reduction/scripts/Carbon3Ra52PackV6Audit2752.py`.

---

## Per-Claim Verdicts

| Component / Claim in `8563cb19bc` | Verdict | Measured / Verified Evidence |
|---|---|---|
| `src/Base85Codec2752.lean` (`decodeNat`, `b85n : String -> Nat`, hyphen-free 85-char alphabet) | **SOUND** | Pure `Init` (0 imports, 0 forbidden tokens, `#print axioms` clean); skips `"` (34), `-` (45), `\` (92) -> **0** `--`/`/-`/`-/` comment-stripper hits possible. |
| `RA-48` Fixes `(A)–(E)` in `Base85PackR3.py` + `MinSyntaxR1.py` + commit metadata on `bundle-0101e` (`29,986` `src/*.lean` files) | **SOUND** (on repo; see defensive note 1) | `0` `b85n` collisions across `29,986` files; `b85n` frozen in `MinSyntaxR1.LEAN_KEYWORDS`; Witnesses `A`, `B`, `C`, `D` + commit message **100% fixed**; `28,105` total repo R3 replacements (`25,783` hex across `362` files + `2,322` dec across `218` files, `-8,738,928 B` raw pre-R4 delta, measured), `0` non-coercible `BitVec`/`UInt*`/`ZMod`/`Fin` replacements. |
| `tools/decl_shake.py` (`R4` scoping of `local`/`private` effect commands) | **SOUND** | `_local_eff_re` restricts `local`/`private` instances & attributes to their defining module (`-116` dead modules / `-125.9 KB` R4 reported, matching Lean 4 scoping semantics). |
| `tools/pack2752.py` (`R2++` header/namespace coalescing) & `PackAdjacentOpensR5.py` (`RS-18`, default-on) | **SOUND** | `pack2752._parse_member` verifies balanced internal `depth == 0` and `_scope_dirty_prefixes` (`Alias29BroadGuard` mid-file `end <ns>` safely rejected); `PackAdjacentOpensR5` passes 6/6 tokenizer-guarded adversarial checks (`-5 B` per merged `open` line, measured). |
| Standalone `generators/ReaderPack41.py` (`_split_coalesce_header`) & opt-in `PostShortenNamesR6.py` (`RS-17`) | **CONDITIONAL** | Neither affects default `pack2752.py` (`pack2752.py` uses `_parse_member`, not `ReaderPack41.emit`, and `R6` is opt-in `--post-shorten-names` requiring a kernel-on rebuild check). |

**Overall Verdict for `pack2752` v6 (`8563cb19bc`) default pipeline (`R4 -> R3 -> R1 -> R2++ -> R5`) on `bundle-0101e`**: **`SOUND`** (saves `-1.46 MB` to `-1.65 MB` net S2 venue bytes across `R4+R3+R2+++R5` depending on stacked `eval%` table branches, estimated from `59a9719bcf`'s `-1,460,336 B` measured baseline + `-125.9 KB` R4 + `-65 KB` R5 minus overlap with `eval%` migrations).

---

## Detailed Findings & Defensive Hardening Notes

### 1. Verification of All Five `RA-48` Fixes + `astra-w17`'s Synthetic Guard Witness
1. **Witness A (Local `b8` shadowing in `Uniform2754Load{14..23}Join.lean`)**: Resolved. Monomorphic `abbrev b85n : String -> Nat := Uniform2752.Base85.decodeNat` has **0** identifier occurrences across all `29,986` `src/*.lean` files on `bundle-0101e` (`fd9c27ff72`), and `'b85n'` is included in `MinSyntaxR1.LEAN_KEYWORDS` so R1 neither renames `b85n` nor emits `b85n` as a shortened identifier.
2. **Witness B (Stuck `[NatCast ?a]` metavariable on untyped `def wide := 0x...` in `Caps22`)**: Resolved. Monomorphic `(b85n "...")` has concrete type `Nat` without typeclass constraints (`Caps22` lines 11–12 elaborate directly as `Nat`). Across all `29,986` `src/*.lean` files, checking the intersection of `>=32`-digit hex / `>=25`-digit decimal files against all files mentioning `BitVec`, `UInt*`, `USize`, `ZMod`, or `OfNat` (`5` files total) confirms **0** replaced literals appear in non-coercible `OfNat` positions (`Alias29JointWord`, `SignHistoryLimits`, and `SignLogCode2752` all replace pure `Nat` literals; `(b85n "..." : ℚ) / (b85n "...")` in `Uniform2752InteriorBandTicks_q*` coerces via `CoeT Nat ℚ` = `Nat.cast` under `decide +kernel`).
3. **Witnesses C & D (`norm_num`/`linarith` opacity in `Alias29Shortage`, `Whole`, `Middle2049`; `Nat.cast_ofNat` in `LateTotal`)**: Resolved. `0` decimal literals are replaced in all four files.
4. **Commit Metadata**: Resolved. `8563cb19bc` is a single clean commit with no shell expansion artifacts.
5. **Defensive Note on `_in_pure_nat_decl` (`astra-w17` synthetic counterexample)**:
   - As `astra-w17` noted and `Carbon3Ra52PackV6Audit2752.py` reproduces, `_in_pure_nat_decl` inspects the enclosing column-0 `def`/`abbrev` signature (`: ... Nat`) and `src[nxt : pos + 200]`, rather than inner subterm types: on the synthetic snippet `def exampleAmount : Nat := unwrap 12345678901234567890123456789012345678901234567890` (`unwrap : Box -> Nat` with `OfNat Box n` and no `Coe Nat Box`), `pack_hex_literals` performs `1` type-invalid replacement. In addition, the backward-scan stop regex on `Base85PackR3.py:106` (`^(?:theorem|lemma|def|...)`) omits leading `noncomputable` / `@[...]` prefixes when a non-matching declaration follows an earlier pure-`Nat` `def` more than `200` bytes away without `ℚ`/`ℝ`/`ℤ` tokens in `src[nxt : pos + 200]`.
   - **Impact on `bundle-0101e`**: **Zero** (`0` custom non-coercible `OfNat` wrappers or mis-attributed column-0 declarations occur across all `218` decimal-packed files). If desired in v7, adding `(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local)\s+)*` to line 106 and extending `chunk` to the full enclosing declaration body closes the gap syntactically.

### 2. `pack2752._parse_member` vs Standalone `ReaderPack41._split_coalesce_header`
- In `tools/pack2752.py` (`L299–346`), `_parse_member` explicitly verifies balanced internal `namespace`/`section`/`end` depth (`depth == 0`, rejecting mid-file `depth < 0`), rejects `open ... in`, and checks `_scope_dirty_prefixes` before coalescing (`clean_k`). Tested on `src/Alias29BroadGuard.lean` (which closes `end Alias29.Integer` on line 32 and reopens `namespace Alias29.Integer` on line 33), `pack2752._parse_member` returns `None` and safely wraps the module in its own isolated `section ... end`.
- By contrast, `ReaderPack41._split_coalesce_header` (`generators/ReaderPack41.py:531–556`, unused by `pack2752.py`) strips outer `namespace <ns>` / `end <ns>` without checking whether `end <ns>` appears mid-file (`110` files in `src/`) or whether `open ... in` appears in the header (`1` file in `src/`). Standalone `ReaderPack41.py --hoist-options` is therefore marked **CONDITIONAL** (port `_parse_member`'s depth check if standalone `ReaderPack41.emit` is ever invoked directly).
