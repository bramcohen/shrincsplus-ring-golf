# Weighted rank certificate sources

The four tables use the alphabet constants in src/Alias29Alphabet.lean.
The Python code enumerates the rank patterns, then derives the moments,
cost trees and date checks. Run with Python 3, NumPy and an empty output
directory.

```sh
python3 -B generators/weighted_rank/W5RankTables.py "$out"
python3 -B generators/weighted_rank/W5RankMoments.py "$out"
python3 -B generators/weighted_rank/W5RankPrices.py "$out"
python3 -B generators/weighted_rank/checks.py "$out"
for source in "$out"/*.lean; do
  cmp "$source" "src/${source##*/}" || exit 1
done
```
