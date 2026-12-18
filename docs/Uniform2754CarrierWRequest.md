# Request: the carrier mass table `W` (BinBound)

To: the mass-table owner (Dan). From: the D1 carrier link.

All paths are under `uniform2754/hybrid-work/leader/record2756/trade2755/` on branch
`ClydeWallace22/uniform2754-d1high` (a33865978). `HighLoadCarrierSupply.lean` and the carrier
files are not on `main` yet.

## 1. What we need, in one line

We need one Lean object:

    W : ℕ → ℕ → Rolling.Census → CarrierAccept.Shape → ℚ        -- W n d p σ

Here `n` is the load, `d` is a block date, `p` is a bin census and `σ` is a bin shape. With it we
need a proof of `CarrierSupply.BinBound` for every `(n, d)` pair listed in section 3.

This is the keyed-by-`n` variant of 4c, now implemented on our side: `classReal W` prices a row
of load `n` with `W n`.

## 2. The types

| Object | Definition | Evidence |
|---|---|---|
| `W` | `ℕ → ℕ → Rolling.Census → CarrierAccept.Shape → ℚ` (`W n` is passed to `pinRate`, which takes `ℕ → Census → Shape → ℚ`) | CarrierClassReal.lean:97, :116, :135, :164; CarrierPinClassM.lean:202 |
| `Rolling.Census` | `structure { centers a b c d : ℕ }`, `load = centers+a+b+c+d` | HighSourceRolling.lean:9-17 |
| census of a bin | `b.P = census u.next`, counts of lanes labeled `centered, a, b, c, d` (label `none` is not counted) | ChainRepairPhysicalBin.lean:28, ChainRepairPhysicalLaneCount.lean:18 |
| `CarrierAccept.Shape` | `ℕ × ℕ × ℕ × ℕ × ℕ × ℕ` = `(k, fresh, survivors, marks, early, returns)` of a block | HighLoadCarrierAccept.lean:38-41 |
| bin shape / mass | `shapeOf (binBlock g d b)`, `massOf w = w.rank * w.marker` | HighLoadCarrierSupply.lean:73, HighLoadCarrierAccept.lean:43 |

## 3. Where `W` is read, and the domain that matters

**The path.** `W n d` reaches the price in one place only. A row of load `n` prices with
`pinRate n j s (W n)` (`classPrice`, CarrierClassReal.lean:97), and the rate of a key index is

```
pinRate n j s (W n) i = rateOf' … s (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W n d)).step d)
```

(CarrierPinClassM.lean:202-206). The parts are:

- **`binTable n B`** (HighLoadCarrierSupply.lean:125-132):
  - its source list is `censusesUpTo n` (every census with all five fields ≤ n, :40);
  - its rows are `shapesUpTo n` (valid shapes with all six fields ≤ n, :92), with mass `max (B p σ) 0`.
- **validity of a shape** (`shapeValid`, :82): `survivors ≤ k + fresh`, `early ≤ marks` and `returns ≤ marks`.
- **`rolled`** (HighLoadCarrierRolled.lean:35) runs backward from the fixed terminal table at date 36:
  - `rolled L d = roll (L d) (rolled L (d+4))`;
  - `roll S T z = Σ_{p ∈ source} T p · entry S p z` (HighSourceRollingRecurrence.lean:41-43).
- **`entry S p z`** is 0 unless `p.load ≤ z.load` (`active`, `entryZero`, :22, :55). Since the start census has load ≤ n, only `p.load ≤ n` affects the price.

**Dates.** `datesFrom s = [s, s+4, …, 32]` (HighLoadCarrierPaid.lean:40), so `datesFrom 36 = []`.
At `s = 36` the price does not read `W` at all.

- **`PinAllM` form, kept** (`pinAllM_classReal`, CarrierClassReal.lean:135, bound at :139):
  - it covers every row and every `s ≡ 0 mod 4` with `s ≤ 36`;
  - that gives d ∈ {0, 4, 8, …, 32} (9 dates) for every n = 29..73 (45 values; the 129 rows are 40 + 44 + 45 loads at widths 16, 32 and 64, and `BinBound` does not depend on the width);
  - **405 `(n, d)` obligations.**
- **What the cells actually use.** Among the 30,186 cells, the starts are:

  | Start `s` | Cells |
  |---|---:|
  | 36 (no `W`) | 14,890 |
  | 99 (guard, no `W`) | 213 before re-pointing, 129 after |
  | 16, 20, 24, 28, 32 | the rest |

  - Cells with `s < 36` exist only for n = 29..60.
  - The required dates are as follows:

    | n | earliest `s` | dates `d` | `(n, d)` pairs |
    |---|---:|---|---:|
    | 29..53 | 16 | 16, 20, 24, 28, 32 | 25 × 5 = 125 |
    | 54..60 | 28 | 28, 32 | 7 × 2 = 14 |
    | 61..73 | none | (no `W` needed) | 0 |

  - **139 `(n, d)` obligations** in total.
  - **Done on our side.** `PinCellsM` (CarrierClassLink.lean:226) is `PinAllM` restricted to each cell's own start. `pinCellsM_classReal` (CarrierClassReal.lean:164) proves it from `WaveCap` and from `BinBound` only on `pinPairs` (CarrierClassLink.lean:453), the 139 pairs above as a kernel-checked list: `pinPairs_length` (139 distinct aligned pairs), `pinPairs_cover` (every guard cell off s = 99 reads only these) and `pinPairs_used` (each is read by some cell). `carrier_class_link_table_real` (CarrierClassReal.lean:198) and `carrier_class_link_table_exact_off` (CarrierGuardExact.lean) now take `BinBound` in this form.

**Census domain.** Only `p.load ≤ n` matters, which is `C(n+5, 5)` censuses (278,256 at n = 29 and 21,111,090 at n = 73).

- `BinBound` quantifies over all `p` and `σ`.
- For `p.load > n`, no available bin has census `p` (`binLoad`, HighLoadCarrierSupply.lean:170).
- So there `BinBound` only asks `0 ≤ W n d p σ`. **Set `W = 0` there.**

**Shape domain.** A shape `σ` matters only if some available bin at date `d` has that shape with positive mass.

- Elsewhere `BinBound` again only asks `0 ≤ W`. **Set `W = 0` off the support.**
- The support must still contain every `(p, σ)` that carries positive available mass. If any were missing, `BinBound` would fail there.

**Sign.** Every value must be `≥ 0`, since `V = ∅` in `BinBound` forces `0 ≤ W n d p σ`.

## 4. The exact statement each `W n d` must satisfy

```lean
-- HighLoadCarrierSupply.lean:117
def BinBound (g q f d : ℕ) (M : Policies) (B : Census → CarrierAccept.Shape → ℚ) : Prop :=
  ∀ z : Lanes n, ∀ p : Census, ∀ σ : CarrierAccept.Shape, ∀ V : Finset (Bin n),
    (∀ b ∈ V, b.available g q f d M z ∧ b.P = p ∧ shapeOf (binBlock g d b) = σ) →
    Set.InjOn (fun b => (anon z (chart g d b)).strip) V →
    (∑ b ∈ V, massOf (binBlock g d b)) ≤ B p σ
```

Here `Bin.available g q f d M z b := ∃ u : Leg n, u.source g d = z ∧ u.valid g q f d M ∧ groupOf g d u = b`
(ChainRepairPhysicalGrouped.lean:20).

**Required instances, per load `n`:**

    CarrierSupply.BinBound (n := n) CarrierPolicy.defaultBudget n (Wave.cap n) d
      (CarrierPolicy.defaultPolicy n) (W n d)

The parameters are:

| Parameter | Value | Evidence |
|---|---|---|
| `g` | `defaultBudget = 4` | HighLoadCarrierPolicy.lean:1664 |
| `M` | `defaultPolicy n` (the default policy at load q = n) | HighLoadCarrierPolicy.lean:1660; HighLoadCarrierPolicyApply.lean:34-35; CarrierLink.lean:57-59 |
| `q` | `n` | — |
| `f` | `Wave.cap n`, the `capN` constant of Alias29WaveNumbers.lean (`cap29` at :7 … `cap73` at :95), with `Wave.valid n (Wave.cap n)` (`validN`) | — |

This is the `WaveCap n n (cap n)` that `waveCapOf` produces (HighLoadCarrierClosePaid.lean:46, :73). Taken together, `q` and `f` give `WaveCap r.q (q r) (f r)` with `q r = r.q` and `f r = cap r.q` (CarrierClassReal.lean:167).

**4c. One `W` shared across `n`, or keyed by `n`.**

- **Before**, `classReal W` shared one `W` across all rows, so `W d p σ` had to bound the available mass at `(p, σ)` for every n = 29..60 at once, which means the maximum over n.
- **Now keyed by `n`**: each row reads `W n` (`classPrice W k n …`, CarrierClassReal.lean:97), so each `W n d` only has to bound load `n`, which allows a tighter table.
- A shared table still fits: take `W n := W'` for every `n`.

## 5. Size: a dense table is not possible

**Dense counts.** Over `censusesUpTo n × shapesUpTo n`, the counts are:

| Count | Value |
|---|---|
| valid shapes in `shapesUpTo n`, n = 29 | 2.1·10^8 |
| valid shapes in `shapesUpTo n`, n = 73 | 4.7·10^10 |
| censuses with `load ≤ n` × valid shapes, n = 29 | 5.9·10^13 |
| censuses with `load ≤ n` × valid shapes, n = 73 | 9.8·10^17 |
| summed over the 139 `(n, d)` pairs | about 10^19 |

So neither a CSV nor a Lean literal table of all entries is possible. The gates are 32 MiB total and 8 MiB per file (`uniform2754/DEPENDENCIES.md:113`). Even the price side cannot enumerate `binTable n (W n d)` as defined: its source list has `(n+1)^5` entries, 2.2·10^9 at n = 73.

**Two formats work**, in order of preference:

1. **Closed form (preferred).**
   - A Lean `def W (n d : ℕ) (p : Census) (σ : Shape) : ℚ` given by a formula, for example a product or polynomial in the fields of `p` and `σ`, with `W = 0` off an explicit support predicate.
   - The `BinBound` proofs are symbolic, one theorem per `(n, d)` or one uniform theorem in `n` and `d`.
   - No data files. This is the only option that also fits the file-count gate (1,000 entries) comfortably.
2. **Sparse exact table.**
   - The **support** is the list of `(n, d, p, σ, value)` with value > 0. Everything else is 0.
   - The **format** is a CSV with columns `n,d,centers,a,b,c,d_lanes,k,fresh,survivors,marks,early,returns,num,den`. `num/den` is the exact reduced rational, or a dyadic `a/2^e` rounded up, which keeps literals short and stays sound because it is an upper bound.
   - The **proof** is `BinBound` in Lean for the `W` that reads this list (default 0). The proof must show that no available bin has `(p, σ)` outside the support with positive mass.
   - We would emit it as a Lean table module, chunked into at most 3 files.
   - **Please report the support size first.** If it is above roughly 10^5 rows per file, we need format 1.

**What `decide` can and cannot check.**

- Can check: a sparse `W` table's shape, sign and support. It **cannot** check `BinBound` itself, which quantifies over `Lanes n` and `Finset (Bin n)`.
- So whatever the format, `BinBound` has to come as a proof, not a decide check.

## 6. What we do with it

Section 3 of CarrierCellCert (`T/Uniform2754CarrierCellCert.py`) turns `W` into one certificate value per carrier cell:

1. compute exactly an upper bound on `priceM / unitCap` at each of the **10,569** carrier cells with `s < 36` (another 10,664 carrier cells have s = 36 and do not read `W`, including the 6 class-8 cells re-booked at tk' = 2);
2. round up to `a / 2^e`;
3. check `a / 2^e ≤ 11/10 · z` by `decide +kernel`, in a 0.5 MiB data module.

One reduction still has to be proved once: `priceM ≤ unitCap · value` (`PriceCert`). It needs `W` in a form the start weights and the rolling recurrence can be evaluated on, which again means a closed form or a sparse support.

**Checklist for the reply:**

- [ ] `W` keyed by `n` (4c; our side now reads `W n d`), or a shared `W'` with `W n := W'`
- [ ] format 1 (closed form) or format 2 (sparse), and for format 2 the support size per `(n, d)`
- [ ] `BinBound` for the 139 `(n, d)` pairs of `pinPairs` (section 3; `pinCellsM_classReal`), or all 405 (`pinAllM_classReal`)
- [ ] confirmation that the parameters are `g = 4`, `q = n`, `f = Wave.cap n`, `M = defaultPolicy n`
