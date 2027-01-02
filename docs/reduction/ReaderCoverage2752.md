# The profile coverage target changes after Product cuts

W21.85 uses the seven pilot assignments in WholeBatch2752 at
1ff9d29b20 and the all-45 flat WSR283 assumptions of W21.81.
This is a diagnostic about the optional 50% transfer target,
not a requirement of the verifier. Count no additional credit.

## A necessary trade

The starting body B=60640.995204 CPU seconds carries assigned
weight P=30975.478679 if all seven transfers hold. Hence
2P−B=1309.962154. The starting excess in worker seconds is

    B + 9191.854815 + 18.8·283 − 72000 = 3153.250019.

Take h seconds saved inside assigned classes and u saved
outside. Add e serial unassigned CPU seconds. Let c be newly
assigned weight on the changed body, disjoint from retained
assignments. Let T be other elapsed seconds charged separately.
For half coverage require

    B − h − u + e ≤ 2(P − h + c).

For the wall target even if every saved second removes one
second of idle as well as its work, require

    3153.250019 + 2e + 2T ≤ 2(h+u).

This assumes the launch charges and the occupancy of retained
work stay fixed. With quantities in microseconds the following
statement eliminates h.

~~~lean
theorem coverage_gap (h u e c T : ℕ)
    (half : h + e ≤ 1309962154 + u + 2*c)
    (deadline : 3153250019 + 2*e + 2*T ≤ 2*(h+u)) :
    533325711 + 4*e + 2*T ≤ 4*(u+c)
~~~

Double half, add deadline and cancel 2h and the smaller
constant. Consequently even with e=T=0 no cuts confined
to the assigned weights can both remove this excess and
retain half coverage without new assignments. At least
133.331428 CPU seconds of u+c are necessary on the integer
grid. With 20 extra serial seconds the floor rises to
153.331428. This obstruction can also be removed by changing
startup, parallelism or the chosen transfer target.

## Concrete choices

For the following model keep the WholeBatch ratios applicable
to their remaining work, including the discounted Step and
Shape amounts. Assign W21.62–64 and 80 to the union of
Contract and Guard. Put 65–66, 71 and 74–75 against Shape.
Charge 55 as 20 new serial seconds without a profile. Put
82–84 and 79 against Contract. Thus u=0. Keep C unpriced
and E as the existing placeholder. A changed implementation
can invalidate even these conditional transfers.

| Set | Body CPU s | Assigned CPU s | Share rounded down | Added weight needed s | Wall room s |
|---|---:|---:|---:|---:|---:|
| W21.81 first | 58330.995204 | 28645.478679 | 49.10% | 520.018923 | 83.3749905 |
| Add 82 | 58180.995204 | 28495.478679 | 48.97% | 595.018923 | 158.3749905 |
| Also 83 | 57680.995204 | 27995.478679 | 48.53% | 845.018923 | 408.3749905 |
| Also 84 | 57080.995204 | 27395.478679 | 47.99% | 1145.018923 | 708.3749905 |
| Also 79 | 56930.995204 | 27245.478679 | 47.85% | 1220.018923 | 783.3749905 |

Each row keeps both width hypotheses and the same launches.
Wall room assumes every nonsingleton body uses both cores.
The last two rows require the larger-word pilot. For the
penultimate row a common 3% checking fraction on just the
assigned work at replay speed one would cost 821.86436037 s,
already over the allowance. The largest such fraction rounded
down to parts per million is 25857. Use weighted ratios with
separate unknown classes for actual pilot updates. If seeking
half coverage at that point, target at least 1145.018923 s
of *previously unassigned* donor weight. Additional profiles
of the same classes can improve precision without changing
this coverage count.

Run python3 -I -B docs/reduction/scripts/ReaderCoverage2752.py.
Output digest with LF
23a3f158a8d8be0b6ceeb7cad2b54aa8c391f67341f29d5871c714ad354fe7f8.
