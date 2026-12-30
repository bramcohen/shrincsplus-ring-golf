# Band certificate cost: the transport per site

Measured on shard (0,21,0) of [InteriorBandInputs](InteriorBandInputs2752.md) with one-file Lean and serial kernel timings (`Elab.async false`). This note is a starting point for a cheaper per-site bound or a closed form.

## Where the time goes

The prices of a band are `Rates.rates`. With a selection-vector certificate (`Rates.Cert`, `rates_of_cert`) each slot t ≤ 35 is checked alone. `certB` in `Uniform2752InteriorBandShardCert0210` is that check.

| Piece | Kernel time | Peak |
|---|---|---|
| `tariff TK 21 c`, built in the kernel (the packed columns) | 28 s | 6 GB |
| The same tariff as a literal, checked once (`TariffLit21cNNN`) | 37–44 s, once per coverage value | 6.5 GB |
| `price` with a literal tariff | 0.13 s | small |
| One slot of `certB` (8 flags, up to 10 sites each) | 4.5 s | 1.5 GB |
| Four slots of one block in one declaration | 23 s | 5.7 GB |
| All 36 slots of band 0 in one declaration | out of memory at 8.7 GB after 32 s | |

The kernel shares nothing across slots or flags. That holds even when every slot is given the full certificate in place of `sel.take t`, so the site terms are syntactically identical. Each site costs about 50 ms. Almost all of that is `Transport.fast`.

## What `Transport.fast` computes

`site s block flags` builds the eleven price rows at lags 9…19 from the selection vectors (zero for slots outside 0…35 or for a near block whose flag bit is off). It then adds

    fast F guard rows = early guard rows
                      + maxdot F.joint (jointPrices guard rows)
                      + Σ_{k<6} maxdot (F.lags[k]) (sel rows[5+k]),

where `maxdot rows a = max_r dot a r` and `sel` drops the first two entries.

| Table | Rows × width |
|---|---|
| `FN.joint` (no guard) | 48 × 32 |
| `FG.joint` (guard) | 130 × 40 |
| `lags` (shared) | 7, 6, 5, 4, 3, 2 rows × 8 |

That is about 1,800 multiply-adds per unguarded site. Each is a chain of list and `Nat` reductions in the kernel.

## How much is repeated

For the 100 bands of the shard, over the certificate slots 0…35:

| Count | Total | Per band |
|---|---|---|
| Site evaluations as written (`per` for each slot and flag) | 206,848 | 2,068 |
| Distinct `(s, block, flags)` (the Python `lru_cache` key) | 69,304 | 693 |
| Distinct `(s, rows)` (the actual transport input) | 21,804 | 218 |

`pricesOf` repeats the same `per` calls for the charges (`finish`, 44 slots), so a band costs about twice the certificate.

## The figure

At 4.5 s per slot, `certB` costs about 160 s per band, and the charges about as much again. That is about 5 min per band and about 8 h per 100-band shard. There are 9,704 bands in all.

Deduplicating to the 218 distinct transport inputs per band would cut the site work by about 9.5×, if each distinct value were checked once and looked up, for example as a per-band literal of site values. A per-site closed form or a cheaper upper bound on `fast` would cut the constant itself.
