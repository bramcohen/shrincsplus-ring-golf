# Independent Audit of `NonceGenuineSwap2752` (`91d0278ec1`, `R.14.1`)

Audited paper: `docs/reduction/NonceGenuineSwap2752.md` at `91d0278ec1255c7d5b7abf80b8a250c3d939541e` on `origin/bramcohen/astra-w23-nonce-bundle` (transcribed in `src/Uniform2752NonceMatching.lean`, `src/Uniform2752NonceGenuineMatch.lean`, and `src/Uniform2752NonceGenuinePhysical.lean` at `e6d8e294ad54f08c3dd82cc406b9f07a3f5376af`, with lifted-row conjugation in `src/Uniform2752NonceFreshSplit.lean` and `src/Uniform2752NonceFreshLaw.lean` at `6c4079e92c`).
Executable check: `docs/reduction/scripts/Carbon3NonceGenuineSwapAudit2752.py` (`python3 tools/replay_notes.py Carbon3NonceGenuineSwapAudit2752`).

---

## 1. Verdict Summary: **ALL 6 CLAIMS `SOUND`** (`0` False Claims)

| # | Claim in `NonceGenuineSwap2752.md` (`91d0278ec1`) | Verdict | Independent Verification & Exact Reasoning |
|---|---|---|---|
| **C1** | For any partial matching `R : D → I → Prop` (`I = Loc ⊕ Message`) single-valued in both directions (`index` and `query`), `Matching.perm : (v, h) ↦ (R.flip.read h v, R.read v h)` is an involutive permutation of `(I → V) × (D → V)` even when `D` omits genuine addresses and `I` retains unused non-`.seed` locations | **`SOUND`** | Verified in `Uniform2752NonceMatching.lean`: at a matched `(q, i)`, `R.hit` followed by `R.flip.hit` returns `h q` (and symmetrically `v i`); at an unmatched `q ∈ D` or unmatched `i ∈ I` (either `form l ≠ .seed` or an omitted genuine address `∉ D`), `R.miss` (resp. `R.flip.miss`) acts as identity on both passes. Retaining non-`.seed` `Loc` indices in `I` preserves the uniform `Loc → BitVec 256` type and cardinality required by `NonceSlotMarginal2752`. |
| **C2** | Defining `R q (inl l) ↔ form l = .seed ∧ q.val = deepQuery (seedCell sk l)` and `R q (inr m) ↔ q.val = saltQuery sk m` gives a two-sided partial matching on `D × (Loc ⊕ Message)` whose matched queries all satisfy `Gen sk q.val` | **`SOUND`** | Verified in `Uniform2752NonceGenuineMatch.lean`: `query` uniqueness follows by `Subtype.ext`. For `index` uniqueness: `inl l = inl k` uses `encode_eq`, `cell_inj`, and `(seedCell sk l).1 = l`; `inr m = inr n` uses `(saltWire sk m).2.2 : saltPayload (saltQuery sk m) = m`; cross-cases contradict low-byte tags `seedTag = 231` (`encode_eq` + `deep_low`) vs `saltTag = 2` (`salt_value`). `matchedGen` holds by `seed_gen sk l e.1` (requiring `form l = .seed`) and `(saltWire sk m).2.1`. |
| **C3** | For `W(v, h) := (matching sk D).read v h` and any mask `A : D → Prop` avoiding `Gen sk`, `W(v, overlay A h z) = overlay A (W(v, h)) z` | **`SOUND`** | At matched `(q, i)`, `matchedGen` yields `Gen sk q.val`, hence `¬ A q`, so both sides equal `v i` (`hit`). At unmatched `q`, `miss` evaluates both sides to `if A q then z q else h q`. |
| **C4** | With `cover : ∀ a, request (installationSeed sk) a ∈ D`, `physical sk cover r v h := install (installationSeed sk) D cover r (W(v, h))` commutes with `overlay A _ z` for every `A` avoiding `Gen sk` | **`SOUND`** | Verified in `Uniform2752NonceGenuinePhysical.physical_commute`: first rewrite `W(v, overlay A h z)` by C3; then at request sites `q = select sd D cover a` (`sd = installationSeed sk`), `request_gen sk sd a (installationSeed_ok sk)` gives `Gen sk q.val` (so `¬ A q`) and `Fair.fill_at` evaluates `install` from `r` alone on both sides; off request sites (`∀ a, request sd a ≠ q.val`), `untouched` passes `install` through `overlay` on both sides. |
| **C5** | `physical` (install-after-swap) equals the `#567` replacement (`ReaderColumnInputs2752` / `ReaderColumnRepair2752`, swap-after-install on `originalAt`), satisfying `physical_hit` (`= v i` on matches) and `physical_miss` (`= install sd D cover r h q` off matches) | **`SOUND`** | `requestTag` proves `(request sd a).2.toNat % 256 = 1`, which is disjoint from `231` (`seedTag`) and `2` (`saltTag`) (`matchedOffRequest`). Because request writes (`low = 1`) and seed/salt match writes (`low ∈ {231, 2}`) have disjoint supports in `D`, applying `install` after `W(v, h)` agrees pointwise with overwriting `install sd D cover r h` at matched genuine seed/salt addresses. |
| **C6** | Conjugating `Matching.perm` by `joinWords : ((Loc → BitVec 256) × (Message → BitVec 256)) ≃ (Loc ⊕ Message → BitVec 256)` (`Sum.elim`) while holding ticket, prefix, and ordinal coordinates `(t, ordinal)` fixed preserves `coinAt` and yields `originalAt` at the mapped row definitionally equal to `physical` (`rfl`), with zero hypotheses on the selected row | **`SOUND`** | Verified against `Uniform2752NonceFreshSplit.exchangeGenuine` and `Uniform2752NonceFreshLaw.freshCoordinates`: `exchangeGenuine` leaves `FixedTickets` (raw ticket `r`, coin ticket, tag ticket, reserved prefix) and `Fin (roomSize dk)` untouched while replacing `(words, h)` by `(flip.read h v, read v h)`. Under `splitRows.symm`, both `tape` (`coinAt`) and `installed` (`originalAt … = physical …`) hold by **`rfl`**. |

---

## 2. Exhaustive Model & Sharpness Checks (`Carbon3NonceGenuineSwapAudit2752.py`)

Exhaustively verified on a finite wire-tagged domain `|D| = 6` (`q_req0` tag `1`, `q_seed0` tag `231`, `q_nonseed2` tag `231` with `form ≠ .seed`, `q_salt0` tag `2`, `q_freedeep` tag `231` non-`Gen`, `q_freeord` tag `99`) deliberately omitting genuine `seed_query(sk, 1)` and `salt_query(sk, 1)`, with `|Loc| = 3` (`2` `.seed` + `1` non-`.seed`), `|Message| = 2` (`|I| = 5`, `2^5 × 2^6 = 2,048` `(v, h)` states):
- `2,048/2,048` `(v, h)` states satisfy `perm(perm(v, h)) = (v, h)` and bijectivity (`2,048` distinct images), preserving all `3` unmatched `I` coordinates (omitted seed, non-`.seed` `Loc`, omitted salt);
- `4,096/4,096` `(raw, v, h)` triples satisfy `physical == replacement_567` (install-after-swap `==` swap-after-install), `physical_hit`, and `physical_miss`;
- `32,768/32,768` `(A, raw, v, h, z)` tuples across all `2^3 = 8` `Gen`-avoiding masks `A` satisfy both `W` commutation and `physical_commute`;
- `16,384/16,384` lifted `((raw, coin), (seed, salt), ordinal, h)` states satisfy `coin` preservation and `originalAt(mapped) == physical(raw, joinWords(seed, salt), h)`;
- **3/3 hypothesis-sharpness ablations**: (i) dropping `form l = .seed` from `genuineAt` matches non-`.seed` deep cells outside `Gen sk`, breaking `W` overlay commutation when `A` contains `q_nonseed2`; (ii) letting `A` hit `request` (`low = 1 ∈ Gen sk`) breaks `physical_commute`; (iii) letting `A` hit matched `seedCell` (`low = 231 ∈ Gen sk`) breaks `W` commutation.

---

## 3. Cost & Complexity Figures

- **Paper & Lean footprint of `NonceGenuineSwap2752` (`91d0278ec1` / `e6d8e294ad`)**: `3` Lean modules (`Uniform2752NonceMatching.lean` `69` LoC + `Uniform2752NonceGenuineMatch.lean` `98` LoC + `Uniform2752NonceGenuinePhysical.lean` `96` LoC = `263` LoC `measured`, `0` forbidden tokens `measured`), `0 B` RISC-V binary delta (`measured`).
- **Audit replay runtime**: `0.03–0.12 s` (`measured`, pure Python stdlib).
