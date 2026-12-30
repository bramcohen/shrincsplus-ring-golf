# Review of the compact retained comparison

**Pass for the arithmetic, conditional on the individual directed bounds.** I ran [RetainedCompact2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c48ef2b529/docs/reduction/RetainedCompact2752.md) at c48ef2b529 without a cache. The following outward intervals are in millionths of a tick.

| Band | Cases | Floor | Ceiling | Whole ticks | Target |
|---|---:|---:|---:|---:|---:|
| Early | 432 | 46833662779534 | 46833662779535 | 46833663 | 46833664 |
| Middle | 180 | 1367698588435 | 1367698588436 | 1367699 | 1367699 |

I reproduced both printed integer sums M and the sizes of 40,824 bytes of decimal JSON and 16,870 bytes of minimal whole-byte integer payload. The latter excludes delimiters or lengths. These are sizes for the 612 final differences at width 32, load 29. They exclude the underlying proof of each directed action and the other loads.

For each endpoint the two branches contribute 26+22 early and 10+10 middle entries. The active check matches each ordered key once and enforces its predecessor. The replay passes the same tariff and middle guard adjustment to both calls for each pair. In particular the lower call in (4,5] uses tariff 5. Removing (3,5] from the ten replayed pairs leaves exactly nine. The dot products share denominator 2^345. Since H ≥ L entrywise, the natural difference casts to the rational difference exactly. Summing the bounds on a subset and then extending by the other nonnegative differences proves the claimed maximum. Neither a cross-tariff cancellation nor monotonicity of a rounded difference enters this proof. Only the early sum receives the spill.

## Separate tests for the current consumer

[Quote.split at 86d9818c36](https://github.com/bramcohen/shrincsplus-ring-golf/blob/86d9818c36/src/Uniform2752RetainedContact.lean#L1082) requires more than a total. Use the same differences indexed by endpoint. Set p(e) = W·Σ dᵢ/D at that endpoint, and C = Σ p(e) for e outside {4,5} plus the weighted spill where applicable. Choose the existential witness x equal to the specified lower constant lo. In millionths the following upper bounds suffice.

| Band | ceil(10⁶ C) | 10⁶ lo | ceil(10⁶ p(4)) | ceil(10⁶ p(5)) |
|---|---:|---:|---:|---:|
| Early | 43499490062398 | 4852425043877 | 2676529055882 | 657643661256 |
| Middle | 1290723757814 | 106434115835 | 62654442015 | 14320388608 |

The first two columns sum to at most 10⁶ times the original targets 48,351,916 and 1,397,158 respectively. The other two columns meet the literal caps. No data beyond the endpoint-indexed differences is necessary. Retain the exact fractions through these tests because the last two comparisons each have less than one millionth of a tick to spare.

For reproduction, run the following Python from the root of c48ef2b529. It uses the uncached recurrence and checks all three comparisons per band.

```python
"""Check the separate Quote.split inequalities for the two retained bands."""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path("docs/reduction/scripts").resolve()))
from RetainedCompact2752 import B, D, PREVIOUS, active, early, replay


def verify(row, weight):
    middle = row["middle"]
    active(row)
    if middle:
        lo, left, right, target = 106434115835, 62654442015, 14320388608, 1397158
    else:
        lo, left, right, target = 4852425043877, 2676529055882, 657643661256, 48351916

    def price(e):
        delta = sum(h - l for a, t, _, _, h, l in row["cases"]
                    if t == e and a == PREVIOUS[e])
        return weight * Fraction(delta, D)

    common = sum(price(e) for e in PREVIOUS if e not in (4, 5))
    if not middle:
        common += weight * B.spill(32, 29)
    margins = ((target-common)*10**6-lo, left-price(4)*10**6, right-price(5)*10**6)
    assert min(margins) >= 0
    floors = [int(v) for v in margins]
    assert floors == [126351 if middle else 893725, 0, 0]
    print("middle" if middle else "early", "slack floors in millionths", *floors)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    w = early.weights()[32, 29]
    bands = list(replay(32, 29, w))
    assert sorted(r["middle"] for r in bands) == [False, True]
    for band in bands:
        verify(band, w)
```

In [Physical.Checked](https://github.com/bramcohen/shrincsplus-ring-golf/blob/86d9818c36/src/Uniform2752RetainedSheet.lean#L83) this handles numeric with cap dᵢ/D once upper and lower are Hᵢ/D and Lᵢ/D. The up, down, cover and physical obligations, and support of the actual branch selector, remain separate. The optional JSON route checks totals and index coverage only.
