# Independent replay of the W23.MS marked rows

Use python3 -I -B tools/replay_notes.py ReaderStripeAudit2752.
ReaderStripeAudit2752.py uses the inclusive four-axis sums
in ReaderMoment2752. Its pinned b8ee8499f Alias29Alphabet has
the same blob 21d0e0fc757c573723a6c367771f7d61d9278e72 as
the input in MarkStripe2752 at 2c958aae7.

The script evaluates the signed sixteen-neighbor difference
directly at each grid point, with the boundary convention
of MarkStripe2752. It serializes the entries in that note's
order and checks against the published payload digest through
the manifest. This calculation uses no packed count products
and no shifted 1700-bit row words.

| Family | Grid points | Rows | Entries | Max row mass | Payload B |
|---|---:|---:|---:|---:|---:|
| second | 4096 | 512 | 1187 | 510 | 3610 |
| middle | 10000 | 1000 | 2338 | 2890 | 7095 |
| last | 6561 | 729 | 1974 | 4050 | 5850 |

All counts agree. SHA-256 of the three base85 payloads with LF
is 7f587c3b15082a8e5a9d79623251386ea59d62e38ef4026707b308d196355e95.
This is arithmetic evidence for W23.MS only. No price change,
proof validation or runtime extrapolation.
