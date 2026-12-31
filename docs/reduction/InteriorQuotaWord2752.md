# Replay of the 75 Interior allowances

| ID | Stage | Owner | Evidence | μG | Layout B | Seconds |
|---|---|---|---|---:|---:|---:|
| W17.IQ | 3 | astra-w17 | InteriorQuotas2752 at 351f7db4c and table check below | 0 | 0 | 0 |

Run `python3 -I -B generators/InteriorQuotas2752.py`. The input
InteriorJointClosure2752.md has SHA-256
`5f64922439db40c12b3607bc366263a62cec69a3d835ba6d2491500205c44a72`.
The one Lean declaration with its final LF has SHA-256
`7d579d6329ea105e536f147c5a9c0e1cd372b81c6ef91a0ee5781d01ac2651e6`.
The generator checks the three column totals and all 300 bytes of the
little-endian encoding. The Lean test uses tickSum on cs75 directly.
The three totals add to 2220768243. No spill entry enters the word.

To specialize grouped_tickets in InteriorScaled, choose cs75 and
total75.le. For each rate and cost use paid_of_members on the supplied
bill for every group in the image, and capped_groups on the unscaled
sum test. Use the same selected ticket source throughout. This leaves
the physical bills and the 75 quota checks open, including the explicit
alternative W = 0. No savings or timing credit assumed.
