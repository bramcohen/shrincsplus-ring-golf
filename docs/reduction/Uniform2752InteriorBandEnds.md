# Band ends of the interior sieve tables

[`scripts/Uniform2752InteriorBandEnds.py`](scripts/Uniform2752InteriorBandEnds.py) evaluates the
original sieve at all 925 points `q = 4 … 28`, `r = 0 … 2q+4`, and writes
[`scripts/Uniform2752InteriorBandEnds.txt`](scripts/Uniform2752InteriorBandEnds.txt), about a minute of
Python. The sieve is not monotone in `r`: 23 adjacent steps lower some component, by up to a factor
1.55, and 17 of them lie inside a tuned band. Even so, the end of a band of
`Uniform2752InteriorGrid.endpoints(q, False)` is its componentwise maximum in 192 of the 200 bands.
In the other 8, each misses by one `r`, and those points are exactly the tuned `EXTRA` samples.
A bound per band can therefore use the band end plus those 9 points, 209 evaluations in all, but it
cannot go through a lemma that the sieve is monotone in `r`.
